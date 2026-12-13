# 第16题 · 双方 Lean 形式化成果对照

2026-12-03（北京时间）｜第六阶段任务一｜Jandhyala v2 与第五阶段完整交付包

**三匹配结论相同，证明依赖不同。** 对任意 `n ≥ 6`，两套编码都把普通和强非嵌套三匹配的极值写成“存在一张有 `2n` 条边的合格图，并且每张合格图至多有 `2n` 条边”。本项目的最终定理只需 `6 ≤ n`，本轮已从空内核重放。Jandhyala 的同一结论还接收两个已发表几何定理的专用形式。四匹配方面，Jandhyala 已形式化对每个 `n ≥ 9` 的强版反例，并给出普通版上界的若干局部引理。第五阶段主包专攻三匹配。双方均无普通四匹配全阶等式的完整 Lean 入口。

| 论文 v2 的主张 | Jandhyala 标签源码 | 本项目第五阶段 |
|---|---|---|
| 定理 1，三匹配两种极值均为 `2n`，`n ≥ 6` | 上界与最终等式以 `CPHyp`、`PSHyp` 为前提；共同下界已闭合 | 上界、见证及两种极值均闭合 |
| 定理 2，强四匹配极值至少为 `3n+1`，`n ≥ 9` | 全阶存在性已闭合 | 主包无此声明；另有早期九点见证 |
| 定理 3，普通四匹配极值等于 `3n`，`n ≥ 8` | 论文有含有限计算的证明；Lean 覆盖局部窗口、一个例外构型及双计数 | 无四匹配上、下界组装 |

## 1. 受审材料与证据等级

- **对方版本。** 论文第 11 页指定 `jvvk/mathematics` 的 `nonnested-matchings-v2` 标签。远端标签、检出 HEAD 与本地标签解析结果均为 `e55621c7cf812e5b752741a832d17576efc64862`。本地 `后找到文件/Jandhyala_nonnested_matchings_v2.pdf` 与标签内 `paper/nonnested.pdf` 的 SHA-256 均为 `bfd2214fbdf4c23d8f3509705f8f55a7e6ca0071c00690f93eec0ee68c3189b7`。定理编号取自该 PDF，标注日期为 2026-11-26。以下 J 方 Lean 文件均在标签内 `nonnested-matchings/lean/LeanProofs/NonNested/`，命名空间为 `NonNested`。[指定标签](https://github.com/jvvk/mathematics/tree/nonnested-matchings-v2/nonnested-matchings) · [定版论文源文](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/paper/nonnested.tex#L86-L102)
- **本项目版本。** 项目根为 `<local audit directory>`。第五阶段 ZIP 为 `05_Lean形式化/第16题-Lean第五阶段-独立复现审计.zip`，SHA-256 为 `8190ae8913d2687e7a02ca454d0b27b395705c953d574e9c0bc2c974f35e5dba`。其 102 个文件与同级 `第五阶段_独立复现审计/` 逐字节相同，该目录 `SHA256SUMS` 的 101 项全部通过。本报告引用的 P 方 Lean 文件均在该目录 `inputs/Problem16/Problem16/`，命名空间为 `Problem16`。内层 `inputs/phase4.zip` 的 12 个工程文件与本轮隔离构建的输入相同。管理目录旧状态只记到第一阶段；第五阶段的状态及独立审计另存于同一交付包。
- **本轮实际运行。** 用本机固定 Lean 4.19.0 在证明源码的工作副本执行 `lake build`，编译 9 个模块。通过包中 `scripts/Entry.lean` 的四个极值投影、`MatchingCases.lean` 的 30 个断言，并以 `--trust=0` 重跑 `scripts/KernelAudit.lean`、`scripts/ReplayClosure.lean`。新生成的 `KERNEL_CLOSURE.tsv`、`PROJECT_DECLARATIONS.tsv` 与第五阶段记录逐字节相同。可用包中 `INDEPENDENT_LEAN_AUDIT.md`、`AUDIT_ENTRY.log`、`AUDIT_KERNEL.log` 和 `AUDIT_REPLAY.log` 对照。
- **对方验证级别。** 本轮读取完整标签的源码、导入入口、构建清单、声明类型及作者日志，验证 `SOURCE-SNAPSHOT.json` 所列 14 份文件的 SHA-256。对方锁定 Lean 4.34.0 和 Mathlib v4.34.0（提交 `5ed2965256430c3649e86755f9576b54eca72435`）。成功构建及 21 个列名声明的公理输出来自作者归档，本机本轮没有重建该环境。下文“J 方已形式化”据此判定。有限计算的本轮复核另见第 5 节。[版本清单](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/SOURCE-SNAPSHOT.json) · [构建记录](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/build-validation.log#L20-L26) · [声明及公理输出](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/axiom-validation.txt)

## 2. 定义与禁配模式

| 数学对象 | J 方 Lean | P 方 Lean | 对应关系 |
|---|---|---|---|
| 有序顶点、简单边、任意图 | `Defs.lean:26–30`，`Finset (ℕ × ℕ)` 另带 `IsGraph n G`，每边满足 `1 ≤ i < j ≤ n` | `Definitions.lean:6–12,35–38`，`Edge n` 自带两端 `Fin n` 及 `left < right`；`OrderedGraph n := Edge n → Prop` | 顶点平移一位给出保序双射；合法边对应合法边。任意边谓词在这个有限域确定一个边集，反向取成员谓词。孤点、额外边均允许，无环无重边。 |
| 边数及长度 | `G.card`；`Short.lean:26–53` 按端点差筛选 | `Definitions.lean:18–25,41–48`；`GlobalCounting.lean:62–65` 在有序坐标上累加前向边指示函数 | 每条无向边恰计一次。线性长为 `j−i`，三匹配的短边长 1 或 2，长边至少 3。四匹配时 J 的线性阈值改为 4（`K4Plain.lean:45–49`）；论文 §4.1 另用循环长度补边，六条绕回边在线性计数里仍是长边。 |
| 匹配及出现 | `Defs.lean:33–67`，大小为 `k` 的子集，任意两条不同边四端互异 | `ForbiddenPatterns.lean:8–20,43–48,117–126`，按左端递增给出三条前向边；`matching3_iff_six_distinct` | 左端互异保证可唯一排序。六端互异，宿主可在这些点上含其他边；均为保序、非诱导出现。P 的六端编码专用于三匹配。 |
| 普通／弱非嵌套 | `IsNN` 要求不相交且每对都不 `Nested` | `WeakShape` 对已排序的三对边排除 `Nests` | 两条边按左端排序后，右端逆序当且仅当嵌套。分离与交叉均允许。J 的普通极值 `f₃` 对应 P 的 `W₃`。 |
| 强非嵌套 | `IsSNN` 要求 `IsNN`，另要求在首尾边不同时交叉传递 | `StrongShape` 要求 `WeakShape`，以三个自然数标签相等当且仅当相应边交叉 | “相等或交叉”是等价关系，其类可编号；反向由标签相等得到传递性。异类不交叉又不嵌套，必分离。J 的 `f*₃` 对应 P 的 `T₃`。 |
| 避免方向与极值 | `noSNN_of_noNN`，`IsExtremal`（`Defs.lean:103–115`） | `avoidWeak_implies_avoidStrong`（`ForbiddenPatterns.lean:105`），`IsMaximumSize`（`MainTheorem.lean:47–48`） | 避弱图也避强，故 `W₃ ≤ T₃`。两种极值编码都要求取等见证和对任意合格图的上界。 |

六点上按从左到右标为 1 至 6。对方由一般的关系谓词识别形状，也有排除少交叉、全交叉三元组的引理。项目给出了下表的两个充要定理和图上的避免等价式。本轮把对方的交叉传递条件翻译为逐对整数比较，枚举全部 15 个有序六点完美匹配，与第五阶段的 15 行逐项比对，普通 5 种、强 4 种。对任意图的语义对应依据上表的保序双射与排序论证；尚无跨两个 Lean 工程的传送定理。[J 方关系定义](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/Defs.lean#L33-L67) · [J 方三边辅助引理](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/Defs.lean#L135-L229)

| P 中的名称 | 三条边 | 普通 | 强 |
|---|---|---|---|
| M1 | 12、34、56 | 是 | 是 |
| M2 | 12、35、46 | 是 | 是 |
| M3 | 13、24、56 | 是 | 是 |
| M4 | 13、25、46 | 是 | 否，两端边分离，各与中边交叉 |
| M5 | 14、25、36 | 是 | 是 |

P 方位置为 `ForbiddenPatterns.lean:33–48,55–109` 的 `Pattern.shape`、`weakShape_iff_patterns`、`strongShape_iff_patterns`、`avoidWeak_iff`、`avoidStrong_iff`、`M4_weak_only`。避强上界因此允许出现 M4，无三条两两交叉等价于排除 M5。

## 3. 论文定理、引理与双方源码

页码指本地 v2 PDF。标签部分 Lean 注释仍把短边、围栏称为引理 3、4；v2 正文的编号为 4、5。第 11 页复现段所说未形式化的短边引理，在仓库中对应四匹配的引理 6–8；三匹配引理 4 的计数与等号分类均能在源码中定位。[v2 论文](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/paper/nonnested.pdf) · [标签内 Lean 范围说明](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/README.md)

### 三匹配

| v2 结果 | J 方定理及源码位置 | P 方定理及源码位置 | 审计判断 |
|---|---|---|---|
| §2 式 (2)，页 2–3，长边数至多 `2n−7` | `K3.lean:29–108` 的 `card_S`、`noCross3_H`、`card_count`、`card_le_short`。最后一项接受 `CPHyp`，对 `n ≥ 5` 的避强图给出 `e+7 ≤ 2n+s` | `LongEdgeBound.lean:29–45,67–132,164–167`，`short_add_long`、`fill_preserves_no_M5`、`longBound3`。对 `n ≥ 6` 的任意无 M5 图给出 `L+7 ≤ 2n` | 都补齐 `2n−3` 条线性短边。P 自证所需 CP 特例；无 M5 比避强更宽。 |
| 引理 4 前半，页 3，各长度至多 4 条，共至多 8 条 | `Short.lean:96–124` 的 `card_P1_le`、`card_P2_le`、`short_le_eight` | `BasicLemmas.lean:62–95` 的 `unit_count_le_four`、`two_step_count_le_four`、`strong_short_bounds`、`weak_short_bounds` | 双方均证。按五个左端选三边的计数思路也见于 v2，不能据此单列独创。 |
| 引理 4 后半，页 3，恰八条给出两个完整短星 | `Short.lean:126–129,143–268` 的 `ShortStars`、`short_eq_eight`，给出八条实际边及中心间距至少 3 | `BasicLemmas.lean:98–154,224–247` 的 `four_units_pair_up`、`four_run_two_step_le_three`、`gap_of_many_short` 等推出两段单位边及可合并间隙 | J 方完成等号分类。P 的书面材料有双星结构，最终 Lean 只证归纳需要的结构；未推出四条长度 2 边全都接在两个中心上。 |
| 引理 5，页 3，双星对任意边的左右围栏 | `Fence.lean:43–66` 的 `fence_L`、`fence_R`。例如 `j<b` 且边不碰 `a`，即得 `i≤a−2`、`j≥a+2` | `BasicLemmas.lean:172–217` 给出中段独立、公共邻点各侧至多一个 | J 方有完整左右命题。P 的局部限制对象与结论不同。 |
| CP 三交叉上界与 PS 二星，页 2–4 | `Defs.lean:81–82,96–100` 定义 `CPHyp`、`PSHyp`；`K3.lean:128–179` 在超界时得到补边图饱和，两次取二星，再用围栏迫出三条交叉边 | `CapoyleasPach.lean:665–687` 的 `CP.Split.crossing_bound_by_split` 从 `n ≥ 5` 证 CP 有序图上界；无 PS 定理 | P 用计数与合并绕开二星存在性。J 的 PS 接口只需指定线性窗口的存在性；论文引用的唯一性亦未在标签中证明。 |
| 定理 1 上界，页 4 | `K3.lean:128–179` 的 `f3_upper`，避弱上界由避免关系得到 | `MainTheorem.lean:6–45` 的 `caseA_upper`、`upper_induction`、`strong_upper_of_longBound`、`weak_upper_of_longBound` | J 排除饱和等号情形；P 对整个避禁类作一步归纳，合并后无需保留原短边形状。 |
| §1 图 1、式 (1) 的三匹配下界，页 1–2 | `K3.lean:183–224` 的 `lowerGraph`、`card_lowerGraph`、`noNN_lowerGraph` | `LowerBound.lean:6–22,36–62` 的 `lowerGraph`、`lower_avoids_weak`、`lower_avoids_strong`、`lower_edge_count`、`lower_witness` | 同一个 BFT 构造，前五点成团，后来每一点连接头两点。边数从 `n ≥ 5` 起为 `2n`；两方的避免性均有证明体。 |
| 定理 1 全文，页 2、4 | `K3.lean:228–234` 的 `theorem1`，先普通后强 | `MainTheorem.lean:61–64` 的 `maxima_of_capoyleasPach`，先强后弱 | 相同的图类、阈值和两项最大值。参数次序及表示差异不改变数学命题；两项文献前提的处理决定了 Lean 闭合程度。 |

三匹配源码可按固定提交逐行定位。[短边](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/Short.lean#L96-L145) · [围栏](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/Fence.lean#L43-L66) · [上界](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/K3.lean#L128-L179) · [下界与最终定理](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/K3.lean#L183-L234)

### 四匹配

| v2 结果 | J 方定理及范围 | P 方第五阶段 |
|---|---|---|
| 定理 2，页 4–5，强版下界 | `K4.lean:27–46,71–116` 的 `G9`、`card_G9`、`noSNN4_G9`；`:119–176` 的 `addVertex`、`card_addVertex`、`noSNN4_addVertex`；`:180–197` 的 `theorem2`、`strong_conjecture_fails`。九点 28 边，向最右添一点连 1、2、3，全阶归纳。定理只需 `9 ≤ n`，给出下界 | 无全阶对应。早期同图核对见第 5 节 |
| §4.1 式 (3)、§4.3 Theorem PS，页 5、7 | 论文用无四重交叉时的 CP 上界 `6n−21`、三角剖分补全及边属一颗或两颗三星的 PS 性质，得 `L≤3n−15`、缺边集大小 `d=3n−15−L`。`K4Plain.lean:33–49` 编码六条候选弦、位置和长弦在图中，未从任意宿主构造三星或证明上述全局计数 | 无 |
| 引理 6，页 5–6 | 各短长度至多 `2r`，长度 2 或 3 达界的点覆盖及其推论；未见一般 `r` 的声明 | 无；三匹配的长度 1、2 特例不覆盖该引理 |
| 引理 7，页 6 | 无公共顶点且无不嵌套独立对的短边族，至多四条及其等号形状；未见声明 | 无 |
| 引理 8，页 6–7 | `s=16` 且无三点覆盖时的三中心、非中心边和大间距结构；未见声明 | 无 |
| 引理 9(a–f)，页 8，表 1 | `K4Plain.lean` 中 (a) `endWindowA:178`、(b) `endWindowB:201`、(c) `lemmaE:134`、(d) `lemmaM:106`、(e) `closePair1:224`、(f) `closePair2:246`。给定所列边、`StarPos`、`StarLongIn`，与 `NoNN 4 G` 导出矛盾；参数不限于有限实验范围。形式化的是表中各窗口的局部证书 | 无 |
| 引理 10，页 9 | 连续四个远点时，删一点后好窗口可提回；未见声明 | 无；三匹配的相邻合并针对不同性质 |
| 引理 11，页 9–10 | `s=16` 必有好窗口。覆盖和未覆盖两类的有限枚举有代码与输出，未见把引理 8–10、归约、枚举完备性组装进 Lean 的入口 | 无 |
| 引理 12，页 10 | `s=18 ⇒ \|X\|≥3` 部分完成。`K4Plain.lean:269–280` 的 `exceptional` 检查中心为 `a,a+4,a+8` 时指定窗口的最后矛盾；`:285–294` 的 `card_le_two_mul` 证明抽象双计数。识别相同的星、排除桥、对实际星族验证关联次数及完整结论未见声明 | 无 |
| 引理 13，页 10–11 | `s=17 ⇒ \|X\|≥2` 的缺额分类、窗口选择和星比较未见完整声明 | 无 |
| 定理 3，页 5–11 | 书面证明连用式 (3)、引理 11–13 和 BFT 普通下界，得所有 `n≥8` 的等式。未见 `IsExtremal (NoNN 4) n (3*n)` 的 Lean 入口，亦未见全阶普通 `3n` 构造的独立 Lean 定理。强版 `3n+1` 的见证仅保证避强 | 无 |

四匹配源码及论文的全局归约可直接对读。[定理 2](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/K4.lean#L119-L197) · [局部窗口](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/K4Plain.lean#L103-L260) · [例外情形和计数的类型](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/K4Plain.lean#L263-L294) · [论文引理 10–13 及定理 3 的组装](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/paper/nonnested.tex#L479-L606)

## 4. 审查关键结论是否被当作假设

**J 方。** `Defs.lean:81–82` 的 `CPHyp` 量化任意合法的 `n ≥ 5` 点无三交叉图，给出 `e ≤ 4n−10`。`Defs.lean:96–100` 的 `PSHyp` 在同类图达到 `4n−10` 时，对每个合法窗口 `p,p+1,p+2` 提供按循环次序排列的两个顶点和五条二星弦。这两个命题各有定义。`theorem1` 的证明体实际向 `f3_upper` 传入两项，后者调用 CP 计算补边图边数、调用 PS 取得二星。标签中未见两项前提的闭合证明。它们是清楚写在定理类型里的文献输入；作者的 `#print axioms` 列出三项基础公理，与定理仍带这两个参数完全相容。`theorem2` 的类型没有这两个参数。四匹配局部双计数则以“每颗星至少遇到一条缺边，每条缺边至多属于两颗星”为前提，给出 `F.card ≤ 2*X.card`。[CP、PS 的确切形式](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/Defs.lean#L77-L106) · [定理类型及公理输出](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/axiom-validation.txt#L20-L44) · [双计数](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/K4Plain.lean#L281-L294)

**P 方。** `LongEdgeBound.lean:121–132` 定义 `CapoyleasPach3`、`LongBound3` 并证明前者蕴含后者。只读这一段，会遗漏第 164–167 行实际提供的证明。按最终入口向下追踪如下。

| 被审查的前提 | 谁提供证明 | 对任意图成立的依据 |
|---|---|---|
| `strong_maximum_of_longBound`、`weak_maximum_of_longBound` 需要 `long : LongBound3` | `maxima_of_capoyleasPach` 给两者传入已证项 `longBound3`（`MainTheorem.lean:50–64`） | `longBound_of_capoyleasPach capoyleasPach3` 给出 `n≥6` 时任意无 M5 图的长边界。 |
| `longBound_of_capoyleasPach` 需要三交叉上界 | `capoyleasPach3` 调用 `CP.Split.crossing_bound_by_split`（`CapoyleasPach.lean:665–687`） | 强归纳涵盖所有 `n≥5` 的无 M5 图。`graph_roundtrip:577` 将任意图和分割表示接通；有根割弦用 `rooted_cut_step:616`，无合适割弦用 `root_without_cut:639`。 |
| 归纳模板需要 `P → AvoidStrong` 和合并后保持 `P` | `MainTheorem.lean:36–45` 对强类传恒等映射和 `merge_preserves_strong`，对弱类传 `avoidWeak_implies_avoidStrong` 和 `merge_preserves_weak` | `BasicLemmas.lean:254–290` 的 `pattern_lifts` 把合并图的禁形保序提回。模板中 `P` 取遍所选图类，递归图无需仍有八条短边。 |
| 八短边分支需要一对可合并点 | `gap_of_many_short` 从计数与单位边段推出间隙；`strong_merge_pair_of_many_short` 在间隙内选相邻点（`BasicLemmas.lean:163–249`） | 中段有边会产生 M1，两公共邻点同侧会产生 M2 或 M3，故所选点不相邻且至多有两个公共邻点。 |
| 从合并图的上界返回原图 | `GlobalCounting.lean:130–188,223–230` 的 `merge_edge_count`、`merge_loss_le_two`、`selected_merge_no_internal` | 精确损失为公共邻点数加上点对内部边的指示值。所选内部边不存在，损失至多 2，配合小一阶上界得到 `2n`。 |
| 最大值达到 | `MainTheorem.lean:50–59` 代入 `lowerGraph` 及其两项性质 | 见证构造、避禁性和边数分别由 `LowerBound.lean` 证明。图的存在与极值均未作为外部输入。 |

主包清单的外部包数为零，使用 Lean 自带的 Init/Std。第五阶段另做过与 Mathlib 的同环境构建，主定理没有 Mathlib 引理依赖。两方受审 Lean 源码剔除注释及字符串后，均未发现 `sorry`、`admit`、`sorryAx`、自定义 `axiom/constant` 或 `native_decide`。P 方本轮检查主定理和四个投影公理集均为 `propext`、`Classical.choice`、`Quot.sound`。空内核重放中 2,331 个可达声明（项目 515、Init 1,816）全部通过，可达 `unsafe/partial` 均为零。项目全库另有 97 个编译器生成的 `unsafe` 实现和 1 个 `partial` 实现，均不在最终闭包。两方的可信基础包括各自 Lean 内核；标准公理清单本身不验证自然语言语义，所以仍需第 2 节的对照。

**判定。** 第五阶段包中存在正常的条件引理。本轮对最终定理没有发现把所需长边界、短星分类、可合并性或极值上界作为未兑现假设引入的情况。闭包清单第 1534、1739、1808、1839 行分别定位分割上界、CP 专用项、长边界和最终入口。

## 5. 计算证据与历史成果

| 证据 | 能支持的结论 | 本轮核验 |
|---|---|---|
| P 的 `MATCHING_CASES.tsv`、`MatchingCases.lean` | 六点相对次序的定义测试；弱 5 种、强 4 种。可据保序重标解释任意三匹配的形状 | 重跑 30 个已有 Lean 断言，并将整表与 J 的关系定义作独立枚举比对。全阶边数来自第 4 节的归纳。 |
| J 的 `verify/recheck_g9.py` | `n=9,10,11,12` 的指定强避禁图分别有 28、31、34、37 条边 | 本轮重跑通过。全阶存在性由 `K4.lean:180` 的 Lean 归纳支持，有限图的边数不自动等于最优值。 |
| J 的 Computation 1 / 2 | 引理 11 证明中的有限分支。前者有 16 个双小间距的未覆盖族、1,024 种放置；后者两份实现留下 15,984 个有覆盖的族 | 查验脚本及归档输出，本轮重跑 `verify/recheck_k4/compare_lists.py`，确认两份现成名单各有 15,984 个不同元素且集合相等。未重新生成名单或重做所有窗口搜索。 |
| J 的 SAT 与变异测试 | 两种编码核对普通 `k=4,n=8…13` 的极值。表 1 有 `n≤19` 的计算核对；修改命题后原证明被拒是测试结果 | 读取 `values.out`、`recheck_values.out` 和复现说明；本轮未重跑 SAT 或整套变异测试。程序输出、Lean 中的有限 `decide` 证明和全称归纳分别计证。 |
| P 项目早期四匹配结果，独立于第五阶段包 | 选题技术包 `选题阶段/03技术试探/16题/第16题.zip`（项目参考索引中的 C 包），`lean/Counterexample.lean:115–145` 的 `witnessEdges`、`witnessAvoids`、`refutesConjecture26StrongUpper` 用一个九点图否定普遍强版上界 | 按项目索引定位并核过 ZIP 和源码 SHA-256，本轮用 Lean 4.19.0 对该单文件复编通过。零基边表重标为一基后，与 J 的 `G9` 同图，缺边恰为 12、13、15、16、23、25、26、35。对应的整个 `n≥9` 定理仅见于 J 标签。 |

计算来源分别是[九点系列验图](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/verify/recheck_g9.py)、[未覆盖族的输出](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/verify/k4_uncovered.out)、[两份名单的核对](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/verify/recheck_k4/compare_lists.py)和[独立 SAT 输出](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/verify/recheck_values.out)。早期技术包由项目 `未归类文件/新建文件夹/REFERENCES.md:27,37` 指明；归档的 `PROJECT_STATUS.research-baseline.md` 记录了当时已知的反例。它与 J 定理 2 在九点处重叠，发现过程及优先权不能由相同边表推定。

## 6. A–D 结论

**A．形式化覆盖增加了什么？** 与指定标签相比，P 新增了三匹配上界的一步合并归纳、模式提升与精确损失公式，以及无 M5 有序图上界的内核证明，使定理 1 对全部 `n≥6` 的两个极值同时闭合。P 还显式证明了五种弱、四种强形状的充要分类。另一方面，J 完成了八短边双星、双星围栏、强四匹配全阶下界和普通四匹配的若干局部结果。覆盖的差异发生在不同命题和依赖上。

**B．哪些属于独立的数学证明贡献？** 就两条受审路线而言，最清楚的是 P 对八短边情形的处理。从较弱的“有两段单位边”推出中间独立区间和至多两个公共邻点，把上界归纳到全体小一阶图。它给出与 J 的二星论证不同、可单独审查的组合证明。`INDEPENDENT_PROOF.md:7,24–52` 明载项目内相邻合并思路的来源。另有 `CP.light_pair`、`CP.crossing_bound`（`CapoyleasPach.lean:125–178`）用最短长弦／轻点对、每次损失至多 4 给出 CP 特例的另一份证明；它与分割证明共享计数设施，未进入主定理闭包。主链的双子图与单秩层计数承袭 CP 原证明；固定根等步骤是专门化实现。双星计数、公共下界、`2n` 数值及九点图均有重叠来源。本审计能确认不同的推导，不能据源码和日期认证发现在信息上完全独立或文献首创。[CP 原文 §§1–2](https://mathweb.ucsd.edu/~asuk/cp.pdf) · [BFT 的构造与边数界](https://arxiv.org/html/2512.15461v2#S2.SS2)

**C．还依赖什么？** P 的书面证明第 22 行引用 BFT 推论 2.7 的特例 `L≤2n−7`，Lean 已在包内补证。三交叉界是已知 CP 定理的有序图上界特例；未形式化任意参数、全部取等构造或任意凸点集的几何模型。P 的主链无 PS 参数。J 的定理 1 保留 CP、PS 两项前提，定理 2 只需阶数条件。J 的定理 3 在书面层还用更高阶的 CP、PS、星结构和有限枚举，在 Lean 层只覆盖前述局部蕴含。[PS 原文](https://arxiv.org/abs/0706.3121) · [J 方前提源码](https://github.com/jvvk/mathematics/blob/e55621c7cf812e5b752741a832d17576efc64862/nonnested-matchings/lean/LeanProofs/NonNested/Defs.lean#L77-L100)

**D．能否整理为形式化数学研究论文？** 可以。可核实的论文主题是“非嵌套三匹配极值的一步合并证明及其 Lean 形式化”。现有材料已给出完整命题、替代证明、独立构建与可重放的依赖证据。整理时应对照 Jandhyala v2 定理 1、BFT 构造和 CP 专门化，说明书面六点基例与 Lean 五点起归纳的区别，并交代历史四匹配见证的范围。该判断支持开始整理；投稿所需的文献新颖性评价、机器辅助工作的署名与披露、同行评议结论均不在此次证明审计之内。具体未覆盖项见[形式化缺口](FORMALIZATION_GAPS.md)。
