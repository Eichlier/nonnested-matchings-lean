# 论文与 Lean 声明索引

**审查入口**　Barát–Freschi–Tóth《Matchings avoiding ordered patterns》v2 §2.2 猜想 2.6 在 k = 3 时的陈述，与 Jandhyala《Non-nested matchings in ordered graphs: the cases k = 3 and k = 4》v2 定理 1 对应。项目书面证明第 5 行写为 W₃(n) = T₃(n) = 2n，n ≥ 6。Lean 的合取顺序是先强（T₃）后弱（W₃）。[BFT v2 §2.2](https://arxiv.org/html/2512.15461v2#S2.SS2) · [第六阶段固定版本的 Jandhyala 论文](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/paper/nonnested.pdf) · [项目书面证明](evidence/INDEPENDENT_PROOF.md#L5)

调用 `Problem16.maxima_of_capoyleasPach hn`，其中 `hn : 6 ≤ n`，即可得到下列四个分量。`IsMaximumSize P m` 把“达到 m”和“所有图至多 m”组成一个合取。[定义和最终定理，第 47–64 行](Problem16/Problem16/MainTheorem.lean#L47)

| 论文中的主张 | 从定理返回值取出 | 核对内容 |
|---|---|---|
| 强版达到 2n | `.1.1` | 存在有序图 G，`AvoidStrong G ∧ edgeCount G = 2 * n` |
| 强版至多 2n | `.1.2` | 对每张 G，`AvoidStrong G → edgeCount G ≤ 2 * n` |
| 弱版达到 2n | `.2.1` | 存在有序图 G，`AvoidWeak G ∧ edgeCount G = 2 * n` |
| 弱版至多 2n | `.2.2` | 对每张 G，`AvoidWeak G → edgeCount G ≤ 2 * n` |

第五阶段的独立入口 `IndependentPhaseFive.expectedSignature` 用完整类型接收原定理，另外四项分别投影。见[检查源码](checks/Entry.lean)和[本次运行的类型与公理输出](logs/theorem.log)。

## 从书面论证定位源码

下表“书面”行号均指包内所附《主定理的独立重建》。Lean 声明均位于 `Problem16` 命名空间，表中省略此前缀。最后一列给出模块及可定位的行号。

| 数学位置 | Lean 声明 | 对应关系与源码位置 |
|---|---|---|
| 书面第 5、11 行，有序简单图与边数 | `Edge`、`OrderedGraph`、`Forward`、`edgeCount` | 论文顶点 1 至 n 减一后对应 `Fin n`。边的两个端点严格递增，计数逐对累加前向边。见 [Definitions 6–38](Problem16/Problem16/Definitions.lean#L6) 和 [GlobalCounting 62–65](Problem16/Problem16/GlobalCounting.lean#L62)。 |
| BFT 定义 1.3、1.4，§2.2，书面第 11–20 行，匹配、强弱模式及避免 | `Matching3`、`Realizes`、`WeakShape`、`StrongShape`、`AvoidWeak`、`AvoidStrong` | 三条边按左端排序，六端点互异。宿主图可以有额外边。弱形状排除每对嵌套，强形状还要求交叉恰好对应同块。见 [ForbiddenPatterns 16–48](Problem16/Problem16/ForbiddenPatterns.lean#L16) 和[六端点等价式，第 122 行](Problem16/Problem16/ForbiddenPatterns.lean#L122)。 |
| 书面第 15–20 行，形状穷尽与 W₃ ≤ T₃ | `weakShape_iff_patterns`、`strongShape_iff_patterns`、`avoidWeak_implies_avoidStrong` | 弱类含 M1–M5，强类含 M1、M2、M3、M5。禁止所有弱模式的图也禁止所有强模式。见 [ForbiddenPatterns 55–109](Problem16/Problem16/ForbiddenPatterns.lean#L55)。 |
| BFT 推论 2.7 的三匹配特例，Jandhyala §2 式 (2)，书面第 22 行 | `CP.Split.crossing_bound_by_split`、`capoyleasPach3`、`longBound3` | 无 M5 时，先得到 `edgeCount G + 10 ≤ 4*n`，再补齐短边得到 n ≥ 6 时 `longCount G + 7 ≤ 2*n`。见 [CapoyleasPach 665–687](Problem16/Problem16/CapoyleasPach.lean#L665) 和 [LongEdgeBound 121–132、164–167](Problem16/Problem16/LongEdgeBound.lean#L121)。 |
| Jandhyala 引理 4 的计数部分，书面第 30–36 行 | `unit_count_le_four`、`two_step_count_le_four`、`strong_short_bounds`、`caseA_upper` | 长度 1 和 2 的边各至多四条。若总数至多七条，加长边上界即可。见 [BasicLemmas 62–95](Problem16/Problem16/BasicLemmas.lean#L62) 和 [MainTheorem 6–13](Problem16/Problem16/MainTheorem.lean#L6)。 |
| 书面第 33–43 行，八条短边时选择合并点 | `four_units_pair_up`、`four_run_short_le_seven`、`gap_of_many_short`、`selected_merge_no_internal` | 得到一对相邻位置，其间无图边，且公共邻点至多两个。见 [BasicLemmas 98–154](Problem16/Problem16/BasicLemmas.lean#L98)、[224–247](Problem16/Problem16/BasicLemmas.lean#L224) 和 [GlobalCounting 223–230](Problem16/Problem16/GlobalCounting.lean#L223)。 |
| 书面第 45–53 行，合并保持避禁及边数损失 | `mergeAdjacent`、`pattern_lifts`、`merge_preserves_strong`、`merge_preserves_weak`、`merge_edge_count`、`merge_loss_le_two` | 合并图中的模式可提回原图。对所选点对，损失等于公共邻点数，故至多为 2。见 [BasicLemmas 261–290](Problem16/Problem16/BasicLemmas.lean#L261) 和 [GlobalCounting 130–188](Problem16/Problem16/GlobalCounting.lean#L130)。 |
| Jandhyala 定理 1 的上界，书面第 26–53 行 | `strong_upper_of_longBound`、`weak_upper_of_longBound` | 两个辅助引理显式接收 `LongBound3`。内部一步归纳以五点图至多十条边起步。书面稿从六点起步，数学结论相同。见 [MainTheorem 15–45](Problem16/Problem16/MainTheorem.lean#L15) 和 [GlobalCounting 196–206](Problem16/Problem16/GlobalCounting.lean#L196)。 |
| BFT §2.2 图 4，Jandhyala §1 图 1，书面第 55–57 行 | `lowerGraph`、`lower_avoids_weak`、`lower_avoids_strong`、`lower_edge_count`、`lower_witness` | 前五个顶点成团，其余每点连接头两个顶点。同一张图同时避弱、避强，n ≥ 5 时有 2n 条边。见 [LowerBound 6–62](Problem16/Problem16/LowerBound.lean#L6)。 |
| Jandhyala v2 定理 1，书面第 5、59–65 行 | `IsMaximumSize`、`maxima_of_capoyleasPach`、`six_maxima` | 最终定理将已证 `longBound3` 传给两项极值引理，调用者只需给出 `6 ≤ n`。边界 n = 6 的两项最大值均为 12。见 [MainTheorem 47–81](Problem16/Problem16/MainTheorem.lean#L47)。 |

第六阶段报告按固定版本逐项对照了 Jandhyala 的几何证明与本项目的相邻点合并证明。Jandhyala 引理 4 后半的短星等号分类、引理 5 的完整左右围栏，以及该文四匹配定理 2、3，均在本发布包的声明索引范围之外。对于两个工程的图表示，第六阶段给出了保序重标号及谓词解释的一致性论证。跨工程的 Lean 传送定理仍属另一项工作。[对照报告 §2–3](evidence/phase6/LEAN_COMPARISON.md) · [范围说明](evidence/phase6/FORMALIZATION_GAPS.md)
