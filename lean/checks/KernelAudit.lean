import Lean
import Lean.Replay
import Lean.Util.ForEachExpr
import Problem16

open Lean

namespace PhaseFiveKernelAudit

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
def target : Name := `Problem16.maxima_of_capoyleasPach

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def namesText (ns : List Name) : String :=
  String.intercalate " " ((ns.mergeSort Name.lt).map toString)

/-- Include projection structure names and literal types as well as explicit constants. -/
def exprDependencies (e : Expr) : IO NameSet := do
  let acc ← IO.mkRef ({} : NameSet)
  e.forEach fun node => do
    match node with
    | .const n _ | .proj n _ _ => acc.modify (·.insert n)
    | .lit (.natVal _) => acc.modify (·.insert `Nat)
    | .lit (.strVal _) => acc.modify (·.insert `String)
    | .mvar _ | .fvar _ => throw (IO.userError "Free or unresolved metavariable in stored declaration")
    | _ => pure ()
  acc.get

def direct (ci : ConstantInfo) : IO NameSet := do
  let mut deps ← exprDependencies ci.type
  if let some v := ci.value? true then
    deps := deps ++ (← exprDependencies v)
  -- Include related kernel declarations for inductives, constructors and recursors.
  match ci with
  | .inductInfo i => deps := (i.all ++ i.ctors).foldl (fun s n => s.insert n) deps
  | .ctorInfo i => deps := deps.insert i.induct
  | .recInfo i =>
    deps := i.all.foldl (fun s n => s.insert n) deps
    for rule in i.rules do
      deps := (deps.insert rule.ctor) ++ (← exprDependencies rule.rhs)
  | _ => pure ()
  return deps

def inspectClosure (env : Environment) (out : System.FilePath) : IO Unit := do
  let checkedEnv := env.checked.get
  let mut seen : NameSet := {}
  let mut pending := [target]
  let mut edges := #[]
  let mut axioms : List Name := []
  let mut bad : List Name := []
  let mut partials : List Name := []
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := checkedEnv.find? n | throw (IO.userError s!"Missing kernel declaration {n}")
    let deps ← direct ci
    if let .axiomInfo _ := ci then axioms := n :: axioms
    if ci.isUnsafe then bad := n :: bad
    if ci.isPartial then partials := n :: partials
    edges := edges.push s!"{n}\t{origin env n}\t{kind ci}\t{ci.isUnsafe}\t{ci.isPartial}\t{namesText deps.toList}"
    pending := deps.toList ++ pending
  let header := "declaration\tmodule\tkind\tunsafe\tpartial\tdirect_dependencies\n"
  IO.FS.writeFile (out / "KERNEL_CLOSURE.tsv") (header ++ String.intercalate "\n" edges.qsort.toList ++ "\n")
  IO.println s!"closure root={target} declarations={edges.size} unsafe={bad.length} partial={partials.length}"
  IO.println s!"closure_axioms=[{namesText axioms}]"
  unless bad.isEmpty && partials.isEmpty && (axioms.all permitted.contains) &&
      permitted.all axioms.contains do
    throw (IO.userError s!"Closure exception: unsafe={bad}; partial={partials}; axioms={axioms}")
  for n in [`Problem16.capoyleasPach3, `Problem16.longBound3, `Problem16.CP.Split.crossing_bound_by_split] do
    unless seen.contains n do throw (IO.userError s!"Expected crossing-bound dependency absent: {n}")

run_cmd do
  let env ← getEnv
  let some path ← IO.getEnv "P16_AUDIT_OUT" | throwError "Set P16_AUDIT_OUT"
  let out : System.FilePath := path
  let checkedEnv := env.checked.get
  let mut rows := #[]
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut theoremCount := 0
  let mut unsafeCount := 0
  let mut partialCount := 0
  let mut problems : Array String := #[]
  for (n, ci) in checkedEnv.constants.toList do
    let m := origin env n
    unless `Problem16 |>.isPrefixOf m do continue
    project := project.insert n ci
    if ci.isTheorem then theoremCount := theoremCount + 1
    if ci.isUnsafe then unsafeCount := unsafeCount + 1
    if ci.isPartial then partialCount := partialCount + 1
    if let .axiomInfo _ := ci then problems := problems.push s!"project axiom {n}"
    let axioms ← collectAxioms n
    -- Compiler-only implementations are listed too. All proof-bearing declarations must pass.
    for ax in axioms do
      if ax == `sorryAx || (!ci.isUnsafe && !permitted.contains ax) then
        problems := problems.push s!"{n} uses {ax}"
    rows := rows.push s!"{m}\t{n}\t{kind ci}\t{ci.isUnsafe}\t{ci.isPartial}\t{namesText axioms.toList}"
  let modules := env.header.moduleNames.filter (fun n => `Problem16 |>.isPrefixOf n)
  let expected := [`Problem16, `Problem16.Definitions, `Problem16.ForbiddenPatterns,
    `Problem16.BasicLemmas, `Problem16.GlobalCounting, `Problem16.CapoyleasPach,
    `Problem16.LowerBound, `Problem16.LongEdgeBound, `Problem16.MainTheorem]
  unless modules.size == expected.length && expected.all modules.contains do
    throwError "Unexpected project module inventory: {modules}"
  let header := "module\tdeclaration\tkind\tunsafe\tpartial\tcollectAxioms\n"
  IO.FS.writeFile (out / "PROJECT_DECLARATIONS.tsv") (header ++ String.intercalate "\n" rows.qsort.toList ++ "\n")
  IO.println s!"modules={modules.size} declarations={project.size} theorems={theoremCount} unsafe={unsafeCount} partial={partialCount}"
  IO.println s!"module_names={namesText modules.toList}"
  unless problems.isEmpty do throwError "Project declaration audit failed: {problems}"
  inspectClosure env out
  -- No project constants are imported into this base. Replay sends safe declarations to addDeclCore.
  -- Lean source files without 'prelude' also have an implicit import of Init.
  let base ← importModules #[{ module := `Init }, { module := `Std }] {} 0
  for (n, _) in project.toList do
    if (base.find? n).isSome then throwError "Project name already present in base: {n}"
  let fresh ← base.replay project
  let mut verified := 0
  for (n, original) in project.toList do
    if original.isUnsafe || original.isPartial then continue
    let some copy := fresh.checked.get.find? n | throwError "Kernel replay missing {n}"
    unless copy.type == original.type && copy.value? true == original.value? true do
      throwError "Replayed type or body differs: {n}"
    verified := verified + 1
  let some (.thmInfo _) := fresh.checked.get.find? target | throwError "Replayed target absent"
  IO.println s!"kernel_replay_base=Init+Std trustLevel=0 project_names_preinstalled=0 checked_project_declarations={verified}"
  IO.println s!"replayed_final_theorem={target}"

end PhaseFiveKernelAudit
