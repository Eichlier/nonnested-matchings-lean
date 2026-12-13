import Lean
import Lean.Replay
import Problem16

open Lean

-- Use the complete list emitted by the independent expression walk. Resolve names against the
-- kernel table, checking both cardinality and spelling to preserve numeric/private name components.
run_cmd do
  let some dir ← IO.getEnv "P16_AUDIT_OUT" | throwError "Set P16_AUDIT_OUT"
  let data ← IO.FS.readFile (System.FilePath.mk dir / "KERNEL_CLOSURE.tsv")
  let mut wanted : Std.HashSet String := {}
  for line in (data.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let name := (line.splitOn "\t").head!
    if wanted.contains name then throwError "Duplicate in closure inventory: {name}"
    wanted := wanted.insert name
  let source := (← getEnv).checked.get
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  for (name, info) in source.constants.toList do
    if wanted.contains name.toString then
      if info.isUnsafe || info.isPartial then throwError "Ineligible for kernel replay: {name}"
      if let .axiomInfo _ := info then
        unless [`propext, `Quot.sound, `Classical.choice].contains name do
          throwError "Unexpected axiom in replay set: {name}"
      declarations := declarations.insert name info
  unless declarations.size == wanted.size do throwError "Unresolved or ambiguous names in inventory"
  let empty ← mkEmptyEnvironment 0
  unless empty.checked.get.constants.toList.isEmpty do throwError "Initial kernel environment was not empty"
  -- The primitive quotDecl installs Quot, Quot.mk, Quot.lift and Quot.ind together and requires Eq.
  -- Install it exactly once. Supply the original equality inductive and its constructor first.
  let mut eqBlock : Std.HashMap Name ConstantInfo := {}
  for n in [`Eq, `Eq.refl, `Eq.rec] do
    let some info := declarations[n]? | throwError "Missing {n}"
    eqBlock := eqBlock.insert n info
  let withEq ← empty.replay eqBlock
  let some q := declarations[`Quot]? | throwError "Missing Quot"
  let prim ← withEq.replay (({} : Std.HashMap Name ConstantInfo).insert `Quot q)
  let mut remaining : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in declarations.toList do
    if (prim.find? n).isNone then remaining := remaining.insert n ci
  let finalEnv ← prim.replay remaining
  for (n, original) in declarations.toList do
    let some copy := finalEnv.checked.get.find? n | throwError "Missing replay output {n}"
    unless copy.type == original.type && copy.value? true == original.value? true do
      throwError "Replayed type or body differs: {n}"
  let some (.thmInfo _) := finalEnv.checked.get.find? `Problem16.maxima_of_capoyleasPach
    | throwError "Final theorem absent after replay"
  IO.println s!"initial_constants=0 trustLevel=0 closure_declarations_verified={declarations.size} unchecked_project_imports=0"
  IO.println "kernel_replay_final=Problem16.maxima_of_capoyleasPach"
