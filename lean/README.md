# 第 16 题 · 非嵌套三匹配的极值

对每个整数 **n ≥ 6**，在顶点集为 [n] 的有序简单图中，避免普通（弱）非嵌套三匹配的最大边数 W₃(n)，以及避免强非嵌套三匹配的最大边数 T₃(n)，都等于 **2n**。两种最大值各有一张达到 2n 条边的图，以及适用于每张合格图的上界。

在已构建的工程中 `import Problem16` 即可使用 `Problem16.maxima_of_capoyleasPach`。下列命令同时检查顶点数条件、两个极值及其顺序。

```lean
import Problem16
open Problem16

#check (@maxima_of_capoyleasPach :
  ∀ {n : Nat}, 6 ≤ n →
    IsMaximumSize (AvoidStrong (n := n)) (2 * n) ∧
    IsMaximumSize (AvoidWeak (n := n)) (2 * n))
#print axioms Problem16.maxima_of_capoyleasPach
```

## 复现入口

从本目录运行。第一条命令核验发布文件及其与受审源码的一致性。第二条在新的临时目录内构建并运行全部 Lean 检查。将参数换成官方 Lean 4.19.0 的实际解压目录。首次安装、逐条 Lake 命令及预期输出见[复现说明](REPRODUCIBILITY.md)。

```powershell
python -B .\reproduce.py --verify-only
python -B .\reproduce.py --toolchain 'C:\tools\lean-4.19.0-windows'
```

工程锁定 `leanprover/lean4:v4.19.0`，使用同版发行包的 Init、Std 和 Lake。外部 Lake 包数为 **0**，取得工具链后可离线完成全部发布检查。第五阶段另做过 Mathlib 联合构建，其结果保存在历史审计包中。

## 独立审查入口

| 要核对的事项 | 文件 |
|---|---|
| 论文定理 1、原猜想的三匹配情形、书面证明各步及对应行号 | [论文与 Lean 声明索引](THEOREM_INDEX.md) |
| 主定理的数学前提、最大值的定义及证明体 | [MainTheorem.lean，第 47–64 行](Problem16/Problem16/MainTheorem.lean#L47) |
| 版本、从零构建、公理审计、空内核重放及哈希复核 | [REPRODUCIBILITY.md](REPRODUCIBILITY.md) |
| 9 个 Lean 源文件及 3 个配置文件的逐文件 SHA-256 | [源码哈希清单](SOURCE_SHA256SUMS) |
| 文档、源码、检查程序、日志及证据文件的完整性 | [发布哈希清单](SHA256SUMS) |
| 第五阶段复现文件摘录、第六阶段双方定义与定理的对读 | [第五阶段审计 ZIP](evidence/phase5-audit.zip) · [第六阶段对照报告](evidence/phase6/LEAN_COMPARISON.md) |

**本次发布验证（2026-12-03）**　在无已有 `.lake` 的副本中构建了全部 9 个模块。入口检查验证了强版和弱版各自的见证、上界，以及 n = 6 时的值 12。主定理依赖闭包中的 2,331 项声明已从零信任的空内核环境重放，公理集合恰为 `propext`、`Classical.choice`、`Quot.sound`。本次生成的逐声明表和闭包表均与第五阶段逐字节一致。[构建日志](logs/build.log) · [入口及公理输出](logs/theorem.log) · [内核审计](logs/axioms.log) · [空内核重放](logs/replay.log)

独立审查时可先读索引中“有序图”和“强弱模式”两行，再核对极值的量词。内核检查确认证明项具有声明的 Lean 类型。从论文用语到这些类型的对应依据是保序标号、匹配出现的定义和两份既有审计。15 种六点匹配的 30 个断言提供可复跑的定义核对。发布范围为 k = 3、n ≥ 6。[书面证明](evidence/INDEPENDENT_PROOF.md) · [定义检查](checks/MatchingCases.lean) · [第六阶段范围说明](evidence/phase6/FORMALIZATION_GAPS.md)
