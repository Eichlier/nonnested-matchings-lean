# Verification evidence

The source and historic signature of `Phase8.paper41` cover all finite orders under the three exclusions in Lemma 4.1. The released main theorem uses the strong-avoidance lemma, which also excludes $M_5$. The audit file imports the release and is outside the public theorem's dependency closure. [Certificate](audit/Phase8Checks.lean) · [Types and axioms](audit/phase8_checks.log)

After the full build in the repository [README](../README.md), use the same PowerShell session from the repository root. The run directory contains the built project.

```powershell
$certificate = (Resolve-Path 'verification/audit/Phase8Checks.lean').Path
$bin = Join-Path $toolchain 'bin'
$previousPath = $env:PATH
Push-Location (Join-Path $run 'Problem16')
try {
    $env:PATH = "$bin;$previousPath"
    & "$bin/lake.exe" env "$bin/lean.exe" --trust=0 -DwarningAsError=true -DautoImplicit=false "$certificate"
    if ($LASTEXITCODE -ne 0) { throw 'Certificate check failed' }
} finally {
    $env:PATH = $previousPath
    Pop-Location
}
```

## Finite checks

The immutable historical outputs record the parameters, counts and limits of each run. The local graph tests reach seven vertices, the rectangular incidence tests reach 4 by 4, and the all-graph counts cover orders 5–8. The sparse boundary checks additionally vary their own core and short-edge sizes. These finite enumerations test individual cases. The all-orders statement rests on the proof. The archived environment used Python 3.12.16; the NumPy-based local checks used NumPy 2.3.5. Run the optional commands from the repository root using a fresh output location.

```sh
python -B verification/finite/local/check_local.py --out rerun/local
python -B verification/finite/local/check_boundary.py --out rerun/boundary
python -B verification/finite/global/check_global.py rerun/global
python -B verification/finite/global/check_controls.py rerun/global/results.json rerun/controls.json
```

[Local counts](finite/local/result.json) · [Boundary counts](finite/local/boundary_result.json) · [Global counts](finite/global/results.json) · [Control results](finite/global/controls.json) · [Formal replay log](audit/logs/replay.log)

## Reading the historical logs

The [initial failure](audit/as_found.log) records an extra ZIP in the original working directory. The [clean check](audit/clean_verify.log) passed with exactly the expected files. To reproduce the check, keep all downloads and generated files outside `lean/` and follow the [current instructions](../lean/REPRODUCIBILITY.md).
