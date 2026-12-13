本仓库的 `evidence/phase5-audit.zip` 为复现所需的 18 项原始文件摘录。历史日志中移除了本机路径及相关命令行。原始完整包与摘录分别保留各自的哈希。摘录 SHA-256 为 `0d426904a454dc47b91480654e0b801a273cff5e7bc375c9b44561c9cf5faa21`。

# 从干净环境复现

以下命令从解压后的 `LEAN_RELEASE` 目录运行。发布验证使用 Windows 11 x86-64。保留这份目录作为只读输入，每次构建使用新目录，便于与随包日志比较。

## 1. 固定输入

| 项目 | 版本或取值 |
|---|---|
| Lean | `leanprover/lean4:v4.19.0`，发行提交 `6caaee842e9495688c1567e78c0e68dbb96942aa` |
| Lake | `5.0.0-6caaee8`，随同一 Lean 发行版提供 |
| 项目与目标 | Lake 包 `problem16`，版本 `0.1.0`，默认库目标 `Problem16` |
| 构建选项 | `autoImplicit = false`、`warningAsError = true` |
| 依赖 | 工程显式导入 Std，隐式导入 Init。`lake-manifest.json` 的 `packages` 为空。内核审计工具另导入同版工具链的 Lean 元编程库。 |
| 复现脚本 | Python 3.9 或更新版本，仅用标准库。本次实测 Python 3.12.16。直接执行 Lake 命令只需 Lean 发行版。 |
| 发布实测 | Windows 11 家庭中文版，10.0.22621，x86-64。工具链内 13 个关键文件的哈希已与第五阶段留档值比对。 |

详情可核对[工具链版本文件](Problem16/lean-toolchain)、[Lake 项目配置](Problem16/lakefile.toml)、[依赖锁文件](Problem16/lake-manifest.json)、[本次环境输出](logs/environment.log)和[输入比对日志](logs/provenance.log)。

### 在全新 Windows x64 环境取得工具链

准备 PowerShell、`tar.exe`（Windows 自带）和 Python 3。若 Python 启动器名为 `py`，下文的 `python` 可替换为 `py -3`。下面的代码在临时目录下载并校验固定发行包。已有经核验的同版解压目录时，可直接设置 `$toolchain` 继续。[Lean 4.19.0 官方发行页](https://github.com/leanprover/lean4/releases/tag/v4.19.0)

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

取得工具链后，证明构建和下面的检查均可离线运行。无需安装 Mathlib、Git 或单独编译标准库。第五阶段原包还记录了一次配合 Mathlib v4.19.0 的兼容性构建，该兼容性测试的额外材料仅在本地原包中保留。

## 2. 核验分发副本并执行完整检查

```powershell
python -B .\reproduce.py --verify-only
if ($LASTEXITCODE -ne 0) { throw 'Release hash check failed' }
python -B .\reproduce.py --toolchain "$toolchain"
if ($LASTEXITCODE -ne 0) { throw 'Release verification failed' }
```

第二条 Python 命令打印 `Run directory`。该目录保留工程副本、构建产物和 `logs/`。也可附加 `--run-dir <新目录>` 指定位置。脚本验证全包清单与独立的源码清单，再从第五阶段 ZIP 读取 12 个输入文件与 4 个检查程序逐项比对。冷构建前工程没有 `.lake`，子进程清除继承的 Lean、Lake、Elan 和 Mathlib 环境覆盖项，优先使用给定工具链，禁用 Lake 缓存。构建及审计后再次校验该工程的 12 个输入。

末行应为 `result=PASS`。任一命令返回非零、文件集合或哈希不符、闭包出现额外公理，或重放类型与证明体不一致，脚本均报错退出。发布时的结果见[运行摘要](logs/result.log)。

## 3. 单独执行构建、主定理检查和公理审计

若需逐条检查，可在新的 PowerShell 会话进入发布根目录，沿用第 1 节的 `$toolchain` 或将它设为解压后的绝对路径。以下命令创建一个新工作副本。`Invoke-Checked` 在任一步返回非零时停止。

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

| 检查 | 预期可观察结果 |
|---|---|
| 构建 | 9 个项目模块编译，`Build completed successfully.`。[原始输出](logs/build.log) |
| 主定理 | `Entry.lean` 从单个 `import Problem16` 检查精确类型、四个投影和 n = 6。`#print axioms` 对主定理输出 `[propext, Classical.choice, Quot.sound]`。[入口日志](logs/theorem.log) |
| 定义样例 | `MatchingCases.lean` 对六点的 15 种完美匹配分别检查弱形状和强形状，共 30 项，成功时可无正文输出。[检查源码](checks/MatchingCases.lean) · [退出码](logs/matching.log) |
| 全库公理与可达性 | `KernelAudit.lean` 核验 9 个模块、843 个项目声明，其中 598 个定理。全库生成实现含 97 个 unsafe 和 1 个 partial，主定理闭包两项计数均为 0。745 项安全且非 partial 的项目声明在 Init + Std 基底重放。输出逐声明公理表和依赖表。[审计日志](logs/axioms.log) |
| 空内核重放 | `ReplayClosure.lean` 使用上一步生成的 `KERNEL_CLOSURE.tsv`。预期 `initial_constants=0 trustLevel=0 closure_declarations_verified=2331`，末尾给出 `kernel_replay_final=Problem16.maxima_of_capoyleasPach`。[重放日志](logs/replay.log) |

源文件关键词扫描覆盖 9 个 Lean 文件。静态结果用于定位显式占位符和公理声明。全库公理审计另在内核环境检查声明类别与 `sorryAx` 依赖，闭包审计要求三项允许公理的集合精确相等。[逐文件扫描](logs/source-scan.tsv) · [逐声明公理表](logs/PROJECT_DECLARATIONS.tsv) · [主定理完整闭包](logs/KERNEL_CLOSURE.tsv)

## 4. 源码来源与 SHA-256

`Problem16/` 逐字节取自第五阶段交付的 `inputs/Problem16/`。第五阶段使用第四阶段原包中的完整工程做独立复现，因此部分历史路径出现“第四阶段”。原发布时已核对第五阶段 ZIP 与原审计文件夹中全部 102 个文件、原清单 101 项、内层 ZIP 的 12 个工程文件，以及第六阶段记录的外层 ZIP 指纹。[输入比对日志](logs/provenance.log)

| 可独立比对的对象 | SHA-256 |
|---|---|
| 第五阶段原始交付包（本地存档） | `8190ae8913d2687e7a02ca454d0b27b395705c953d574e9c0bc2c974f35e5dba` |
| 该包内 `inputs/phase4.zip` | `9381ffabf0dbe72cfe1ad7137c1774323e3b850b48fa6f16736e07394936fba3` |
| `SOURCE_SHA256SUMS` 清单文件本身 | `10c6a51bdd86c6efa882e5e4938020ca8a0e681e5927e66fd9d51d645a82e1c8` |
| 本次与第五、六阶段一致的 `KERNEL_CLOSURE.tsv` | `c3ee3124547e14b9c9a7043390552f3552fd0da18761dd25756dcd11b9bc9a7b` |
| 本次与第五、六阶段一致的 `PROJECT_DECLARATIONS.tsv` | `b9fe108d8cbbd8fe12d04fa4a679d340403dcdbd1e08fb5e5182786f550941b5` |

`SOURCE_SHA256SUMS` 为 9 个 Lean 文件和 3 个工程配置分别记录 SHA-256。`SHA256SUMS` 覆盖除自身以外的所有分发文件，路径从本目录起算。执行 `reproduce.py --verify-only` 同时核对两份清单、文件集合与受审输入。使用 GNU 工具时，也可在发布根目录单独执行 `sha256sum -c SOURCE_SHA256SUMS` 和 `sha256sum -c SHA256SUMS`。

`evidence/phase5-audit.zip` 保留历史报告、输入、脚本和旧日志的原始相对位置。`evidence/phase6/` 保存第六阶段的两份对照文档和当时本项目的四份运行输出。`logs/` 保存本次发布新产生的验证记录。历史文档提到的本机绝对路径仅用于追溯。关于论文用语、形式化范围与各声明的关系，见[定理索引](THEOREM_INDEX.md)。
