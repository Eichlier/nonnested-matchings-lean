# Reproducing the Lean proof

Start in the **`lean/` directory** of the checkout or unpacked snapshot. From the repository root run `Set-Location lean` in PowerShell. Keep this directory unchanged. Extra files, including build products, cause the strict file check to fail. The script builds a separate copy.

## 1. Obtain the toolchain

The recorded run used Windows 11 x86-64, Python 3.12.16 and Lean 4.19.0 (commit `6caaee842e9495688c1567e78c0e68dbb96942aa`) with Lake 5.0.0-6caaee8. The script needs Python 3.9+ and only its standard library. Use `py -3` in place of `python` if needed.

The [toolchain pin](Problem16/lean-toolchain), [Lake configuration](Problem16/lakefile.toml) and [lockfile](Problem16/lake-manifest.json) specify the project. The Lake package is `problem16` 0.1.0 and its default target is `Problem16`. Automatic implicit variables are disabled and warnings are errors. The proofs use Init and Std. Audit tools also use the bundled Lean metaprogramming library. No Mathlib installation is required. See the [recorded environment](logs/environment.log).

If you already have the verified toolchain, set `$toolchain` to its extracted directory and skip the download. Otherwise use PowerShell and Windows tar to download and check the [official Windows x64 release](https://github.com/leanprover/lean4/releases/tag/v4.19.0).

```powershell
$ErrorActionPreference = 'Stop'
$installDir = Join-Path ([IO.Path]::GetTempPath()) ('lean419-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $installDir | Out-Null
$archive = Join-Path $installDir 'lean-4.19.0-windows.zip'
$url = 'https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-windows.zip'
Invoke-WebRequest -Uri $url -OutFile $archive
$expected = '2c197a74b6d9c4d46363e34e06591165ed848237ba66de849f8b8d5539eb3895'
if ((Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash -ne $expected) { throw 'Toolchain ZIP hash mismatch' }
tar.exe -xf $archive -C $installDir
if ($LASTEXITCODE -ne 0) { throw 'Toolchain extraction failed' }
$toolchain = Join-Path $installDir 'lean-4.19.0-windows'
& "$toolchain\bin\lean.exe" --githash
& "$toolchain\bin\lake.exe" --version
```

## 2. Check the files and run the proof

The first check works without a toolchain. Both commands work offline after installation.

```powershell
python -B .\reproduce.py --verify-only
if ($LASTEXITCODE -ne 0) { throw 'Release hash check failed' }
python -B .\reproduce.py --toolchain "$toolchain"
if ($LASTEXITCODE -ne 0) { throw 'Release verification failed' }
```

The first command should report 41 distribution files and 12 audited project files. It checks both manifests, verifies the audit ZIP and compares the project inputs and four check programs with the archived copies.

The second command prints a run directory containing a fresh project, build products and logs. To choose the location, pass `--run-dir` with a new path outside `lean/`. The script clears inherited toolchain overrides in child processes, disables the Lake cache and checks the project inputs again after the build. Look for `result=PASS` in the [run summary](logs/result.log). A mismatch or a failed command stops the run.

## 3. Optional manual inspection

Use a fresh PowerShell session in `lean/` with `$toolchain` set as above. This sequence changes environment variables for that session. It exposes the individual Lean checks. Use Section 2 for file and audit-table comparisons.

```powershell
$ErrorActionPreference = 'Stop'
$releaseDir = (Get-Location).Path
$runDir = Join-Path ([IO.Path]::GetTempPath()) ('p16-manual-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $runDir | Out-Null
Copy-Item -LiteralPath (Join-Path $releaseDir 'Problem16') -Destination $runDir -Recurse
$projectDir = Join-Path $runDir 'Problem16'
if (Test-Path -LiteralPath (Join-Path $projectDir '.lake')) { throw 'Expected a fresh source tree' }
Get-ChildItem Env: | Where-Object Name -Match '^(LEAN_|LAKE_|ELAN_|MATHLIB_|P16_)' | Remove-Item
$env:LAKE_NO_CACHE = '1'
$env:XDG_CACHE_HOME = Join-Path $runDir 'cache'
$env:ELAN_HOME = Join-Path $runDir 'elan'
$env:P16_AUDIT_OUT = (New-Item -ItemType Directory -Path (Join-Path $runDir 'logs')).FullName
$bin = Join-Path $toolchain 'bin'
$env:PATH = "$bin;$env:PATH"
$lake = Join-Path $bin 'lake.exe'
$lean = Join-Path $bin 'lean.exe'
$checks = Join-Path $releaseDir 'checks'
function Invoke-Checked {
    param([string]$Executable, [string[]]$Arguments)
    & $Executable @Arguments
    if ($LASTEXITCODE -ne 0) { throw "Command failed ($LASTEXITCODE): $Executable $Arguments" }
}
Push-Location -LiteralPath $projectDir
try {
    Invoke-Checked $lake @('--no-cache', 'build')
    $opts = @('env', $lean, '--trust=0', '-DwarningAsError=true', '-DautoImplicit=false')
    Invoke-Checked $lake ($opts + (Join-Path $checks 'Entry.lean'))
    Invoke-Checked $lake ($opts + (Join-Path $checks 'MatchingCases.lean'))
    Invoke-Checked $lake ($opts + (Join-Path $checks 'KernelAudit.lean'))
    Invoke-Checked $lake ($opts + (Join-Path $checks 'ReplayClosure.lean'))
} finally {
    Pop-Location
}
```

| Step | Expected evidence |
|---|---|
| Build | [Nine modules compile successfully](logs/build.log). |
| Entry | [Entry.lean output](logs/theorem.log) checks the exact type, four projections and n = 6. The axioms are `[propext, Classical.choice, Quot.sound]`. |
| Matching predicates | [MatchingCases.lean](checks/MatchingCases.lean) checks both predicates on all 15 perfect matchings of six vertices. [Exit status](logs/matching.log) records success even when output is empty. |
| Audit | [KernelAudit.lean output](logs/axioms.log) covers 843 project declarations including 598 theorems. The library includes 97 unsafe declarations and one partial declaration. None occur in the main theorem's closure. The audit replays 745 safe, non-partial declarations over Init and Std. |
| Empty-kernel replay | [ReplayClosure.lean output](logs/replay.log) uses the preceding closure table. Check for `initial_constants=0 trustLevel=0 closure_declarations_verified=2331` and `kernel_replay_final=Problem16.maxima_of_capoyleasPach`. |

The [source scan](logs/source-scan.tsv) locates explicit placeholders and axioms. The kernel audit checks declaration kinds, dependencies on `sorryAx` and the exact axiom set. See the [declaration table](logs/PROJECT_DECLARATIONS.tsv) and [dependency closure](logs/KERNEL_CLOSURE.tsv).

## 4. Public evidence and historical provenance

The [public audit ZIP](evidence/phase5-audit.zip) contains **18 files** copied from the earlier audit. These are the 12 project inputs, four Lean checks and two reference tables. Its SHA-256 is `0d426904a454dc47b91480654e0b801a273cff5e7bc375c9b44561c9cf5faa21`.

The 102-file archive, nested earlier ZIP, historical reports and Mathlib compatibility run mentioned in [provenance records](logs/provenance.log) belong to the original local archive. They are outside this extract and are unnecessary for the commands above. The published logs omit machine-specific paths and command lines. The [comparison materials](evidence/phase6/LEAN_COMPARISON.md) retain their historical context.

[SOURCE_SHA256SUMS](SOURCE_SHA256SUMS) covers nine Lean sources and three project configuration files. [SHA256SUMS](SHA256SUMS) covers every file under `lean/` except itself. With GNU tools, run `sha256sum -c SOURCE_SHA256SUMS` and `sha256sum -c SHA256SUMS` from this directory. For the theorem correspondence see the [English map](../supplementary/THEOREM_MAP.md).
