# Non-nested three-matchings in Lean 4

For every integer **n >= 6**, the maximum number of edges of an ordered simple graph on [n] avoiding a non-nested three-matching is **2n** for both the strong and ordinary (weak) patterns. Each maximum combines an extremal example with a universal upper bound.

After building the project, use this type check to confirm the hypothesis and the order of the two conclusions.

```lean
import Problem16
open Problem16

#check (@maxima_of_capoyleasPach :
  ∀ {n : Nat}, 6 ≤ n →
    IsMaximumSize (AvoidStrong (n := n)) (2 * n) ∧
    IsMaximumSize (AvoidWeak (n := n)) (2 * n))
#print axioms Problem16.maxima_of_capoyleasPach
```

## Reproduce the result

Run these commands in `lean/` using Python 3.9 or later. The first checks the distribution without Lean. The second builds a fresh copy and runs all formal checks. Substitute the path to your extracted Lean 4.19.0 installation.

```powershell
python -B .\reproduce.py --verify-only
python -B .\reproduce.py --toolchain 'C:\tools\lean-4.19.0-windows'
```

The project uses Init, Std and Lake from the pinned toolchain and has no external Lake dependencies. Once you have the toolchain you can run the checks offline. See the [reproduction guide](REPRODUCIBILITY.md) for installation, individual commands and expected output.

## Inspect the proof

| Question | Evidence |
|---|---|
| How do the paper and Lean statements correspond? | [English declaration map](../supplementary/THEOREM_MAP.md) and [original index in Chinese](THEOREM_INDEX.md) |
| What exactly is maximized? | [Definitions and final theorem](Problem16/Problem16/MainTheorem.lean#L47) |
| How are the two matching predicates tested? | [Thirty checks on fifteen perfect matchings of six vertices](checks/MatchingCases.lean) |
| Which files are covered by the checksums? | [Nine Lean sources and three configuration files](SOURCE_SHA256SUMS) and [full distribution](SHA256SUMS) |
| Which earlier materials are available? | [18-file audit extract](evidence/phase5-audit.zip), [comparison](evidence/phase6/LEAN_COMPARISON.md), [proof notes](evidence/INDEPENDENT_PROOF.md) and [scope notes](evidence/phase6/FORMALIZATION_GAPS.md) |

## Recorded verification on 3 December 2026

The [clean build](logs/build.log) compiled nine modules. The [entry check](logs/theorem.log) verified the four projections and the value 12 at n = 6. The [audit](logs/axioms.log) found exactly `propext`, `Classical.choice` and `Quot.sound` in the dependency closure of the main theorem. The [empty-kernel replay](logs/replay.log) checked all 2,331 reachable declarations. Both audit tables matched the earlier run byte for byte.

The kernel checks the formal statement. To assess its mathematical interpretation, compare the ordered labels, occurrence predicates and quantifiers with the [paper](../paper/main.pdf). The six-vertex examples check definitions on a finite set. The theorem covers k = 3 and all n >= 6.
