# Theorem map for the revised manuscript

[Paper](../paper/main.pdf) · [Reproduction instructions](../README.md)

The public entry point is `Problem16.maxima_of_capoyleasPach`. For any natural number $n$ with $6≤n$, the conclusion gives attainment and a universal upper bound in each avoidance class, in the order strong, weak. The table below follows the mathematical argument. Short declaration names belong to the namespace `Problem16` unless otherwise indicated.

| Paper | Lean declarations and scope |
|---|---|
| §2, Lemma 2.1 | `Matching3` and `Realizes` encode six distinct ordered endpoints and a non-induced occurrence. `weakShape_iff_patterns` allows all five patterns. `strongShape_iff_patterns` omits $M_4$. `avoidWeak_implies_avoidStrong` supplies the inclusion of admissible graph classes. |
| §3, Lemmas 3.1–3.2 | `unit_count_le_four` and `two_step_count_le_four` bound the two counts. Lemma 3.2 corresponds to several proof steps. `four_units_pair_up` pairs starts, `four_run_two_step_le_three` excludes four consecutive starts in the eight-short-edge case, and `gap_of_many_short` constructs the exterior witnesses used for merging. The type `MergeGap` retains the witnesses needed downstream. |
| §4, Lemma 4.1 | The released statement `merge_local_strong` takes `AvoidStrong G` and `MergeGap G`. Its local contradictions use $M_1$ in the open interval, $M_3$ on the left, and $M_2$ on the right. The separate Stage 8 certificate `Phase8.paper41` takes just these three exclusions and proves the nonedge and common-neighbor bound for arbitrary order. Its scope and provenance appear below. |
| §4, Lemma 4.2 and Corollary 4.3 | `pattern_lifts` treats each of the five patterns. `merge_edge_count` counts common neighbors and the indicator of the internal edge. `selected_merge_no_internal` and `merge_loss_le_two` apply the count to the selected consecutive positions. |
| §5, Lemma 5.1 | `CP.Split.incidence_antichain` excludes comparable occupied cells. `CP.rank_layer_count` uses an indicator for the nonempty layer, equal to one in the paper's hypothesis. Its locally bound row and column predicates are distinct from the later diagram declarations of similar names. |
| §5, Proposition 5.2 | `CP.Split.crossing_bound_by_split` proves the total-edge bound for $n≥5$. The deep-cut branch uses `rooted_cut_step`, safe padding, and `two_child_step`. `two_child_count` supplies the gain of six. `left_lifts` and `right_lifts` exclude three crossings in the children. The private `root_without_cut` gives the other branch. These names within the split proof belong to `CP.Split`. |
| §5, Corollary 5.3 | `capoyleasPach3` packages the internally proved crossing bound at $n≥6$. In `longBound_of_capoyleasPach`, filling the short edges preserves avoidance of $M_5$ and the long-edge count. The resulting `longBound3` at $n≥6$ supplies the input for the final induction. |
| §6, induction | The private `upper_induction` uses `five_vertex_bound`, `caseA_upper`, and the selected merge. Strong and weak avoidance instantiate the graph-class parameter separately. After the upper bound has been proved, subtracting eight gives the improved long-edge estimate for $S=8$. |
| §6, attainment; Theorem 1.1 | `lowerGraph`, `lower_avoids_weak`, `lower_avoids_strong`, and `lower_edge_count` furnish the common construction. `IsMaximumSize` combines attainment with the universal bound. `maxima_of_capoyleasPach` closes both maxima using the proved `longBound3`. |
| §6–7, supplementary checks | `six_maxima`, `six_long_bound`, `CP.crossing_bound` and `CP.parabola_crossing_iff` are available outside the public theorem's dependency closure. The paper's six-vertex edge-deletion argument also serves as a separate check. |

### Scope of the independent certificate

The published proof reaches `Problem16.merge_local_strong` through the eight-short-edge branch. The Stage 8 file imports the release and defines `Phase8.paper41` in a separate namespace. Its three explicit pattern exclusions permit graphs containing $M_5$. It has no place in the release's count of 193 handwritten declarations or in the public theorem's dependency closure. [Independent proof](../verification/audit/Phase8Checks.lean) · [Exact signatures and axiom output](../verification/audit/phase8_checks.log)

### Reading the declaration index

The source column preserves the declaration positions in all eight mathematical modules of the archived map. A ninth module imports the public theorem. Of 193 handwritten declarations, 169 are reachable from that theorem and 24 are outside its closure. For a reachable declaration the last column lists other indexed declarations referenced directly by its type or body. For an unreachable declaration it lists the archived source-level references. Private names and compiler-generated steps can be inspected in the full tables. [Kernel closure](../lean/logs/KERNEL_CLOSURE.tsv) · [Project declarations](../lean/logs/PROJECT_DECLARATIONS.tsv) · [Stage 8 comparison](../verification/audit/theorem_map_check.json)

## Definitions

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `Edge` | [Definitions.lean 6](../lean/Problem16/Problem16/Definitions.lean#L6) | yes | — |
| `OrderedGraph` | [Definitions.lean 12](../lean/Problem16/Problem16/Definitions.lean#L12) | yes | `Edge` |
| `Edge.length` | [Definitions.lean 18](../lean/Problem16/Problem16/Definitions.lean#L18) | yes | `Edge` |
| `Edge.IsShort` | [Definitions.lean 20](../lean/Problem16/Problem16/Definitions.lean#L20) | yes | `Edge`, `Edge.length` |
| `Edge.IsLong` | [Definitions.lean 22](../lean/Problem16/Problem16/Definitions.lean#L22) | no | `Edge`, `Edge.length` |
| `Edge.isLong_iff_not_isShort` | [Definitions.lean 25](../lean/Problem16/Problem16/Definitions.lean#L25) | no | `Edge`, `Edge.IsLong`, `Edge.IsShort` |
| `Forward` | [Definitions.lean 35](../lean/Problem16/Problem16/Definitions.lean#L35) | yes | `Edge`, `OrderedGraph` |
| `Adj` | [Definitions.lean 38](../lean/Problem16/Problem16/Definitions.lean#L38) | yes | `Forward`, `OrderedGraph` |
| `positions` | [Definitions.lean 41](../lean/Problem16/Problem16/Definitions.lean#L41) | yes | — |
| `lengthCount` | [Definitions.lean 45](../lean/Problem16/Problem16/Definitions.lean#L45) | yes | `Forward`, `OrderedGraph`, `positions` |
| `shortCount` | [Definitions.lean 48](../lean/Problem16/Problem16/Definitions.lean#L48) | yes | `OrderedGraph`, `lengthCount` |
| `forward_bounds` | [Definitions.lean 50](../lean/Problem16/Problem16/Definitions.lean#L50) | yes | `Edge`, `Forward`, `OrderedGraph` |
| `mem_positions` | [Definitions.lean 55](../lean/Problem16/Problem16/Definitions.lean#L55) | yes | `positions` |
| `positions_sorted` | [Definitions.lean 60](../lean/Problem16/Problem16/Definitions.lean#L60) | yes | `positions` |
| `forward_iff_edge` | [Definitions.lean 65](../lean/Problem16/Problem16/Definitions.lean#L65) | yes | `Edge`, `Forward`, `OrderedGraph` |
| `mem_length_positions_iff` | [Definitions.lean 80](../lean/Problem16/Problem16/Definitions.lean#L80) | no | `mem_positions`, `Edge.length`, `positions`, `OrderedGraph`, `Forward`, `Edge` |

## ForbiddenPatterns

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `Shape` | [ForbiddenPatterns.lean 6](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L6) | yes | — |
| `Separated` | [ForbiddenPatterns.lean 8](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L8) | yes | — |
| `Crosses` | [ForbiddenPatterns.lean 9](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L9) | yes | — |
| `Nests` | [ForbiddenPatterns.lean 10](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L10) | yes | — |
| `Independent` | [ForbiddenPatterns.lean 12](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L12) | yes | `Crosses`, `Nests`, `Separated` |
| `Matching3` | [ForbiddenPatterns.lean 16](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L16) | yes | `Independent`, `Shape` |
| `WeakShape` | [ForbiddenPatterns.lean 19](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L19) | yes | `Matching3`, `Nests`, `Shape` |
| `StrongShape` | [ForbiddenPatterns.lean 23](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L23) | yes | `Crosses`, `Shape`, `WeakShape` |
| `Pattern` | [ForbiddenPatterns.lean 27](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L27) | yes | — |
| `increasingSix` | [ForbiddenPatterns.lean 31](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L31) | yes | — |
| `Pattern.shape` | [ForbiddenPatterns.lean 33](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L33) | yes | `Pattern`, `Shape`, `increasingSix` |
| `Realizes` | [ForbiddenPatterns.lean 43](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L43) | yes | `Forward`, `OrderedGraph`, `Shape` |
| `Occurs` | [ForbiddenPatterns.lean 46](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L46) | yes | `OrderedGraph`, `Pattern`, `Realizes`, `Pattern.shape` |
| `AvoidWeak` | [ForbiddenPatterns.lean 47](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L47) | yes | `OrderedGraph`, `Realizes`, `WeakShape` |
| `AvoidStrong` | [ForbiddenPatterns.lean 48](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L48) | yes | `OrderedGraph`, `Realizes`, `StrongShape` |
| `independent_nonnested` | [ForbiddenPatterns.lean 50](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L50) | yes | `Crosses`, `Independent`, `Nests`, `Separated` |
| `weakShape_iff_patterns` | [ForbiddenPatterns.lean 55](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L55) | yes | `Crosses`, `Independent`, `Matching3`, `Nests`, `Separated`, `WeakShape`, `independent_nonnested`, `Pattern.shape` |
| `strongShape_iff_patterns` | [ForbiddenPatterns.lean 73](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L73) | yes | `Crosses`, `StrongShape`, `WeakShape`, `weakShape_iff_patterns`, `Pattern.shape` |
| `avoidStrong_iff` | [ForbiddenPatterns.lean 94](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L94) | yes | `AvoidStrong`, `Forward`, `Occurs`, `OrderedGraph`, `StrongShape`, `Pattern.shape` |
| `avoidWeak_iff` | [ForbiddenPatterns.lean 99](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L99) | yes | `AvoidWeak`, `Forward`, `Occurs`, `OrderedGraph`, `WeakShape`, `Pattern.shape` |
| `avoidWeak_implies_avoidStrong` | [ForbiddenPatterns.lean 105](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L105) | yes | `AvoidStrong`, `AvoidWeak`, `Occurs`, `OrderedGraph`, `avoidStrong_iff`, `avoidWeak_iff` |
| `M4_weak_only` | [ForbiddenPatterns.lean 109](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L109) | no | `weakShape_iff_patterns`, `strongShape_iff_patterns`, `Pattern`, `WeakShape`, `StrongShape`, `Pattern.shape`, `increasingSix` |
| `independent_iff_endpoints` | [ForbiddenPatterns.lean 117](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L117) | no | `Independent`, `Separated`, `Crosses`, `Nests` |
| `matching3_iff_six_distinct` | [ForbiddenPatterns.lean 122](../lean/Problem16/Problem16/ForbiddenPatterns.lean#L122) | no | `independent_iff_endpoints`, `Matching3` |

## BasicLemmas

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `edge_length_cases` | [BasicLemmas.lean 7](../lean/Problem16/Problem16/BasicLemmas.lean#L7) | no | `Edge.isLong_iff_not_isShort`, `Edge`, `Edge.IsLong` |
| `ordered_sample` | [BasicLemmas.lean 15](../lean/Problem16/Problem16/BasicLemmas.lean#L15) | yes | `mem_positions`, `positions`, `positions_sorted` |
| `rejectM1` | [BasicLemmas.lean 23](../lean/Problem16/Problem16/BasicLemmas.lean#L23) | yes | `AvoidStrong`, `Forward`, `Occurs`, `OrderedGraph`, `avoidStrong_iff`, `forward_bounds`, `increasingSix`, `Pattern.shape` |
| `rejectM2` | [BasicLemmas.lean 36](../lean/Problem16/Problem16/BasicLemmas.lean#L36) | yes | `AvoidStrong`, `Forward`, `Occurs`, `OrderedGraph`, `avoidStrong_iff`, `forward_bounds`, `increasingSix`, `Pattern.shape` |
| `rejectM3` | [BasicLemmas.lean 49](../lean/Problem16/Problem16/BasicLemmas.lean#L49) | yes | `AvoidStrong`, `Forward`, `Occurs`, `OrderedGraph`, `avoidStrong_iff`, `forward_bounds`, `increasingSix`, `Pattern.shape` |
| `unit_count_le_four` | [BasicLemmas.lean 62](../lean/Problem16/Problem16/BasicLemmas.lean#L62) | yes | `AvoidStrong`, `Forward`, `OrderedGraph`, `lengthCount`, `ordered_sample`, `rejectM1` |
| `two_step_count_le_four` | [BasicLemmas.lean 73](../lean/Problem16/Problem16/BasicLemmas.lean#L73) | yes | `AvoidStrong`, `Forward`, `OrderedGraph`, `lengthCount`, `ordered_sample`, `rejectM1`, `rejectM2`, `rejectM3` |
| `strong_short_bounds` | [BasicLemmas.lean 87](../lean/Problem16/Problem16/BasicLemmas.lean#L87) | yes | `AvoidStrong`, `OrderedGraph`, `lengthCount`, `shortCount`, `two_step_count_le_four`, `unit_count_le_four` |
| `weak_short_bounds` | [BasicLemmas.lean 93](../lean/Problem16/Problem16/BasicLemmas.lean#L93) | no | `strong_short_bounds`, `avoidWeak_implies_avoidStrong`, `AvoidWeak`, `lengthCount`, `shortCount` |
| `four_units_pair_up` | [BasicLemmas.lean 98](../lean/Problem16/Problem16/BasicLemmas.lean#L98) | yes | `AvoidStrong`, `Forward`, `OrderedGraph`, `lengthCount`, `mem_positions`, `positions`, `positions_sorted`, `rejectM1` |
| `FourRun` | [BasicLemmas.lean 125](../lean/Problem16/Problem16/BasicLemmas.lean#L125) | yes | `Forward`, `OrderedGraph` |
| `two_step_window` | [BasicLemmas.lean 128](../lean/Problem16/Problem16/BasicLemmas.lean#L128) | yes | `AvoidStrong`, `Forward`, `FourRun`, `OrderedGraph`, `rejectM1` |
| `four_run_two_step_le_three` | [BasicLemmas.lean 140](../lean/Problem16/Problem16/BasicLemmas.lean#L140) | yes | `AvoidStrong`, `Forward`, `FourRun`, `OrderedGraph`, `lengthCount`, `ordered_sample`, `rejectM2`, `rejectM3`, `two_step_window` |
| `four_run_short_le_seven` | [BasicLemmas.lean 154](../lean/Problem16/Problem16/BasicLemmas.lean#L154) | yes | `AvoidStrong`, `FourRun`, `OrderedGraph`, `four_run_two_step_le_three`, `lengthCount`, `shortCount`, `unit_count_le_four` |
| `forward_of_adj_lt` | [BasicLemmas.lean 157](../lean/Problem16/Problem16/BasicLemmas.lean#L157) | yes | `Adj`, `Forward`, `OrderedGraph`, `forward_bounds` |
| `MergeGap` | [BasicLemmas.lean 163](../lean/Problem16/Problem16/BasicLemmas.lean#L163) | yes | `OrderedGraph` |
| `middle_independent` | [BasicLemmas.lean 172](../lean/Problem16/Problem16/BasicLemmas.lean#L172) | yes | `Adj`, `AvoidStrong`, `Forward`, `MergeGap`, `OrderedGraph`, `rejectM1` |
| `Common` | [BasicLemmas.lean 178](../lean/Problem16/Problem16/BasicLemmas.lean#L178) | yes | `Adj`, `OrderedGraph` |
| `commonCount` | [BasicLemmas.lean 180](../lean/Problem16/Problem16/BasicLemmas.lean#L180) | yes | `Common`, `OrderedGraph`, `positions` |
| `common_neighbor_outside` | [BasicLemmas.lean 183](../lean/Problem16/Problem16/BasicLemmas.lean#L183) | yes | `Adj`, `AvoidStrong`, `Common`, `MergeGap`, `OrderedGraph`, `middle_independent` |
| `at_most_one_left` | [BasicLemmas.lean 193](../lean/Problem16/Problem16/BasicLemmas.lean#L193) | yes | `Adj`, `AvoidStrong`, `Common`, `Forward`, `MergeGap`, `OrderedGraph`, `forward_of_adj_lt`, `rejectM3` |
| `at_most_one_right` | [BasicLemmas.lean 200](../lean/Problem16/Problem16/BasicLemmas.lean#L200) | yes | `Adj`, `AvoidStrong`, `Common`, `Forward`, `MergeGap`, `OrderedGraph`, `forward_of_adj_lt`, `rejectM2` |
| `merge_local_strong` | [BasicLemmas.lean 208](../lean/Problem16/Problem16/BasicLemmas.lean#L208) | yes | `Adj`, `AvoidStrong`, `Common`, `MergeGap`, `OrderedGraph`, `at_most_one_left`, `at_most_one_right`, `commonCount`, `common_neighbor_outside`, `middle_independent`, `ordered_sample` |
| `merge_local_weak` | [BasicLemmas.lean 219](../lean/Problem16/Problem16/BasicLemmas.lean#L219) | no | `merge_local_strong`, `avoidWeak_implies_avoidStrong`, `AvoidWeak`, `MergeGap`, `Adj`, `commonCount` |
| `gap_of_many_short` | [BasicLemmas.lean 224](../lean/Problem16/Problem16/BasicLemmas.lean#L224) | yes | `AvoidStrong`, `Forward`, `FourRun`, `MergeGap`, `OrderedGraph`, `four_run_short_le_seven`, `four_units_pair_up`, `lengthCount`, `mem_positions`, `positions`, `shortCount`, `strong_short_bounds` |
| `strong_merge_pair_of_many_short` | [BasicLemmas.lean 242](../lean/Problem16/Problem16/BasicLemmas.lean#L242) | yes | `Adj`, `AvoidStrong`, `MergeGap`, `OrderedGraph`, `commonCount`, `forward_bounds`, `gap_of_many_short`, `merge_local_strong`, `shortCount` |
| `weak_merge_pair_of_many_short` | [BasicLemmas.lean 249](../lean/Problem16/Problem16/BasicLemmas.lean#L249) | no | `strong_merge_pair_of_many_short`, `avoidWeak_implies_avoidStrong`, `AvoidWeak`, `shortCount`, `Adj`, `commonCount` |
| `collapseIndex` | [BasicLemmas.lean 254](../lean/Problem16/Problem16/BasicLemmas.lean#L254) | yes | — |
| `lt_of_collapse_lt` | [BasicLemmas.lean 256](../lean/Problem16/Problem16/BasicLemmas.lean#L256) | yes | `collapseIndex` |
| `mergeAdjacent` | [BasicLemmas.lean 261](../lean/Problem16/Problem16/BasicLemmas.lean#L261) | yes | `Edge`, `Forward`, `OrderedGraph`, `collapseIndex` |
| `pattern_lifts` | [BasicLemmas.lean 265](../lean/Problem16/Problem16/BasicLemmas.lean#L265) | yes | `Edge`, `Forward`, `Occurs`, `OrderedGraph`, `Pattern`, `collapseIndex`, `lt_of_collapse_lt`, `mergeAdjacent`, `Pattern.shape` |
| `merge_preserves_strong` | [BasicLemmas.lean 280](../lean/Problem16/Problem16/BasicLemmas.lean#L280) | yes | `AvoidStrong`, `Occurs`, `OrderedGraph`, `avoidStrong_iff`, `mergeAdjacent`, `pattern_lifts` |
| `merge_preserves_weak` | [BasicLemmas.lean 286](../lean/Problem16/Problem16/BasicLemmas.lean#L286) | yes | `AvoidWeak`, `Occurs`, `OrderedGraph`, `avoidWeak_iff`, `mergeAdjacent`, `pattern_lifts` |
| `adj_merge_iff` | [BasicLemmas.lean 293](../lean/Problem16/Problem16/BasicLemmas.lean#L293) | yes | `Adj`, `Edge`, `Forward`, `OrderedGraph`, `collapseIndex`, `forward_of_adj_lt`, `lt_of_collapse_lt`, `mergeAdjacent` |
| `collapse_fiber` | [BasicLemmas.lean 311](../lean/Problem16/Problem16/BasicLemmas.lean#L311) | yes | `collapseIndex` |
| `merged_neighbors_union` | [BasicLemmas.lean 317](../lean/Problem16/Problem16/BasicLemmas.lean#L317) | yes | `Adj`, `OrderedGraph`, `adj_merge_iff`, `collapseIndex`, `collapse_fiber`, `mergeAdjacent` |
| `indicator` | [BasicLemmas.lean 339](../lean/Problem16/Problem16/BasicLemmas.lean#L339) | yes | — |
| `local_incidence_loss` | [BasicLemmas.lean 344](../lean/Problem16/Problem16/BasicLemmas.lean#L344) | yes | `Adj`, `Common`, `OrderedGraph`, `collapseIndex`, `indicator`, `mergeAdjacent`, `merged_neighbors_union` |

## GlobalCounting

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `sumBelow` | [GlobalCounting.lean 6](../lean/Problem16/Problem16/GlobalCounting.lean#L6) | yes | — |
| `sum_congr` | [GlobalCounting.lean 10](../lean/Problem16/Problem16/GlobalCounting.lean#L10) | yes | `sumBelow` |
| `sum_add` | [GlobalCounting.lean 18](../lean/Problem16/Problem16/GlobalCounting.lean#L18) | yes | `sumBelow` |
| `sum_zero` | [GlobalCounting.lean 24](../lean/Problem16/Problem16/GlobalCounting.lean#L24) | yes | `sumBelow` |
| `positions_size` | [GlobalCounting.lean 27](../lean/Problem16/Problem16/GlobalCounting.lean#L27) | yes | `indicator`, `positions`, `sumBelow` |
| `skipPos` | [GlobalCounting.lean 38](../lean/Problem16/Problem16/GlobalCounting.lean#L38) | yes | — |
| `sum_delete` | [GlobalCounting.lean 40](../lean/Problem16/Problem16/GlobalCounting.lean#L40) | yes | `skipPos`, `sumBelow`, `sum_congr` |
| `matrixCount` | [GlobalCounting.lean 62](../lean/Problem16/Problem16/GlobalCounting.lean#L62) | yes | `Forward`, `OrderedGraph`, `indicator`, `sumBelow` |
| `edgeCount` | [GlobalCounting.lean 65](../lean/Problem16/Problem16/GlobalCounting.lean#L65) | yes | `OrderedGraph`, `matrixCount` |
| `adj_self_false` | [GlobalCounting.lean 67](../lean/Problem16/Problem16/GlobalCounting.lean#L67) | yes | `Adj`, `Forward`, `OrderedGraph`, `forward_bounds` |
| `orientations` | [GlobalCounting.lean 70](../lean/Problem16/Problem16/GlobalCounting.lean#L70) | yes | `Adj`, `Forward`, `OrderedGraph`, `forward_bounds`, `indicator` |
| `matrix_delete` | [GlobalCounting.lean 78](../lean/Problem16/Problem16/GlobalCounting.lean#L78) | yes | `Adj`, `Forward`, `OrderedGraph`, `forward_bounds`, `indicator`, `matrixCount`, `orientations`, `skipPos`, `sumBelow`, `sum_add`, `sum_congr`, `sum_delete` |
| `outsidePos` | [GlobalCounting.lean 96](../lean/Problem16/Problem16/GlobalCounting.lean#L96) | yes | `skipPos` |
| `outside_coordinates` | [GlobalCounting.lean 98](../lean/Problem16/Problem16/GlobalCounting.lean#L98) | yes | `collapseIndex`, `outsidePos`, `skipPos` |
| `skip_order` | [GlobalCounting.lean 108](../lean/Problem16/Problem16/GlobalCounting.lean#L108) | yes | `skipPos` |
| `outside_forward` | [GlobalCounting.lean 112](../lean/Problem16/Problem16/GlobalCounting.lean#L112) | yes | `Edge`, `Forward`, `OrderedGraph`, `collapseIndex`, `collapse_fiber`, `forward_bounds`, `mergeAdjacent`, `outsidePos`, `outside_coordinates`, `skipPos`, `skip_order` |
| `merge_edge_count` | [GlobalCounting.lean 130](../lean/Problem16/Problem16/GlobalCounting.lean#L130) | yes | `Adj`, `Common`, `Forward`, `OrderedGraph`, `adj_self_false`, `collapseIndex`, `commonCount`, `edgeCount`, `indicator`, `local_incidence_loss`, `matrixCount`, `matrix_delete`, `mergeAdjacent`, `outsidePos`, `outside_coordinates`, `outside_forward`, `positions`, `positions_size`, `skipPos`, `sumBelow`, `sum_add`, `sum_congr`, `sum_delete` |
| `merge_loss_le_two` | [GlobalCounting.lean 183](../lean/Problem16/Problem16/GlobalCounting.lean#L183) | yes | `Adj`, `OrderedGraph`, `commonCount`, `edgeCount`, `indicator`, `mergeAdjacent`, `merge_edge_count` |
| `sum_mono` | [GlobalCounting.lean 190](../lean/Problem16/Problem16/GlobalCounting.lean#L190) | yes | `sumBelow` |
| `five_vertex_bound` | [GlobalCounting.lean 196](../lean/Problem16/Problem16/GlobalCounting.lean#L196) | yes | `Forward`, `OrderedGraph`, `edgeCount`, `forward_bounds`, `indicator`, `sumBelow`, `sum_mono` |
| `matrix_append` | [GlobalCounting.lean 208](../lean/Problem16/Problem16/GlobalCounting.lean#L208) | yes | `Adj`, `Forward`, `OrderedGraph`, `indicator`, `matrixCount`, `matrix_delete`, `skipPos`, `sumBelow`, `sum_congr` |
| `selected_merge_no_internal` | [GlobalCounting.lean 223](../lean/Problem16/Problem16/GlobalCounting.lean#L223) | yes | `Adj`, `AvoidStrong`, `OrderedGraph`, `commonCount`, `edgeCount`, `indicator`, `mergeAdjacent`, `merge_edge_count`, `shortCount`, `strong_merge_pair_of_many_short` |
| `sum_threshold` | [GlobalCounting.lean 232](../lean/Problem16/Problem16/GlobalCounting.lean#L232) | yes | `indicator`, `sumBelow` |

## CapoyleasPach

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `CP.alternates` | [CapoyleasPach.lean 8](../lean/Problem16/Problem16/CapoyleasPach.lean#L8) | yes | `Crosses` |
| `CP.alternates_iff_opposite_arcs` | [CapoyleasPach.lean 10](../lean/Problem16/Problem16/CapoyleasPach.lean#L10) | no | `CP.alternates`, `Crosses` |
| `CP.m5_iff_three_crossings` | [CapoyleasPach.lean 17](../lean/Problem16/Problem16/CapoyleasPach.lean#L17) | yes | `CP.alternates`, `Pattern.shape` |
| `CP.crossers_incomparable` | [CapoyleasPach.lean 27](../lean/Problem16/Problem16/CapoyleasPach.lean#L27) | yes | `Crosses`, `Forward`, `Occurs`, `OrderedGraph`, `CP.alternates`, `CP.m5_iff_three_crossings`, `Pattern.shape` |
| `CP.exterior_unique` | [CapoyleasPach.lean 57](../lean/Problem16/Problem16/CapoyleasPach.lean#L57) | no | `forward_of_adj_lt`, `CP.crossers_incomparable`, `Occurs`, `Forward`, `Common`, `CP.alternates`, `Crosses` |
| `CP.minimal_chord` | [CapoyleasPach.lean 81](../lean/Problem16/Problem16/CapoyleasPach.lean#L81) | no | `Forward` |
| `CP.interior_candidates` | [CapoyleasPach.lean 98](../lean/Problem16/Problem16/CapoyleasPach.lean#L98) | no | `adj_self_false`, `forward_of_adj_lt`, `Forward`, `Common` |
| `CP.count_at_most_three` | [CapoyleasPach.lean 110](../lean/Problem16/Problem16/CapoyleasPach.lean#L110) | yes | `ordered_sample`, `positions` |
| `CP.light_pair` | [CapoyleasPach.lean 125](../lean/Problem16/Problem16/CapoyleasPach.lean#L125) | no | `CP.minimal_chord`, `forward_bounds`, `CP.count_at_most_three`, `CP.exterior_unique`, `CP.interior_candidates`, `forward_of_adj_lt`, `OrderedGraph`, `Occurs` |
| `CP.crossing_bound` | [CapoyleasPach.lean 157](../lean/Problem16/Problem16/CapoyleasPach.lean#L157) | no | `five_vertex_bound`, `CP.light_pair`, `pattern_lifts`, `merge_edge_count`, `OrderedGraph`, `Occurs`, `edgeCount`, `mergeAdjacent` |
| `CP.lineGap` | [CapoyleasPach.lean 183](../lean/Problem16/Problem16/CapoyleasPach.lean#L183) | no | — |
| `CP.lineGap_factor` | [CapoyleasPach.lean 186](../lean/Problem16/Problem16/CapoyleasPach.lean#L186) | no | `CP.lineGap` |
| `CP.lineGap_sign` | [CapoyleasPach.lean 192](../lean/Problem16/Problem16/CapoyleasPach.lean#L192) | no | `CP.lineGap_factor`, `CP.lineGap` |
| `CP.straddles` | [CapoyleasPach.lean 212](../lean/Problem16/Problem16/CapoyleasPach.lean#L212) | no | `CP.lineGap` |
| `CP.parabola_crossing_iff` | [CapoyleasPach.lean 215](../lean/Problem16/Problem16/CapoyleasPach.lean#L215) | no | `CP.lineGap_sign`, `CP.straddles`, `CP.alternates`, `Crosses` |
| `CP.cut_grid_antichain` | [CapoyleasPach.lean 224](../lean/Problem16/Problem16/CapoyleasPach.lean#L224) | yes | `Crosses`, `Forward`, `Occurs`, `OrderedGraph`, `CP.alternates`, `CP.crossers_incomparable` |
| `CP.rank_layer_count` | [CapoyleasPach.lean 231](../lean/Problem16/Problem16/CapoyleasPach.lean#L231) | yes | `indicator`, `ordered_sample`, `positions`, `positions_size`, `sumBelow`, `sum_add`, `sum_congr`, `sum_zero` |
| `CP.Split.Vertex` | [CapoyleasPach.lean 310](../lean/Problem16/Problem16/CapoyleasPach.lean#L310) | yes | — |
| `CP.Split.label` | [CapoyleasPach.lean 314](../lean/Problem16/Problem16/CapoyleasPach.lean#L314) | yes | `CP.Split.Vertex` |
| `CP.Split.Diagram` | [CapoyleasPach.lean 317](../lean/Problem16/Problem16/CapoyleasPach.lean#L317) | yes | — |
| `CP.Split.Diagram.rel` | [CapoyleasPach.lean 327](../lean/Problem16/Problem16/CapoyleasPach.lean#L327) | yes | `CP.Split.Diagram`, `CP.Split.Vertex` |
| `CP.Split.Diagram.graph` | [CapoyleasPach.lean 338](../lean/Problem16/Problem16/CapoyleasPach.lean#L338) | yes | `Edge`, `OrderedGraph`, `CP.Split.Diagram`, `CP.Split.label`, `CP.Split.Diagram.rel` |
| `CP.Split.label_a` (private) | [CapoyleasPach.lean 341](../lean/Problem16/Problem16/CapoyleasPach.lean#L341) | yes | `CP.Split.Vertex`, `CP.Split.label` |
| `CP.Split.label_p` (private) | [CapoyleasPach.lean 342](../lean/Problem16/Problem16/CapoyleasPach.lean#L342) | yes | `CP.Split.Vertex`, `CP.Split.label` |
| `CP.Split.label_b` (private) | [CapoyleasPach.lean 344](../lean/Problem16/Problem16/CapoyleasPach.lean#L344) | yes | `CP.Split.Vertex`, `CP.Split.label` |
| `CP.Split.label_q` (private) | [CapoyleasPach.lean 345](../lean/Problem16/Problem16/CapoyleasPach.lean#L345) | yes | `CP.Split.Vertex`, `CP.Split.label` |
| `CP.Split.coordinate_cases` (private) | [CapoyleasPach.lean 348](../lean/Problem16/Problem16/CapoyleasPach.lean#L348) | yes | — |
| `CP.Split.rel_ordered` | [CapoyleasPach.lean 357](../lean/Problem16/Problem16/CapoyleasPach.lean#L357) | yes | `CP.Split.Diagram`, `CP.Split.Vertex`, `CP.Split.label`, `CP.Split.coordinate_cases`, `CP.Split.label_a`, `CP.Split.label_b`, `CP.Split.label_p`, `CP.Split.label_q`, `CP.Split.Diagram.rel` |
| `CP.Split.forward_diagram` | [CapoyleasPach.lean 362](../lean/Problem16/Problem16/CapoyleasPach.lean#L362) | yes | `Edge`, `Forward`, `CP.Split.Diagram`, `CP.Split.label`, `CP.Split.rel_ordered`, `CP.Split.Diagram.graph`, `CP.Split.Diagram.rel` |
| `CP.Split.sum_interval` (private) | [CapoyleasPach.lean 371](../lean/Problem16/Problem16/CapoyleasPach.lean#L371) | yes | `sumBelow` |
| `CP.Split.sum_blocks` (private) | [CapoyleasPach.lean 377](../lean/Problem16/Problem16/CapoyleasPach.lean#L377) | yes | `sumBelow`, `sum_congr`, `CP.Split.Vertex`, `CP.Split.label`, `CP.Split.label_a`, `CP.Split.label_b`, `CP.Split.label_p`, `CP.Split.label_q`, `CP.Split.sum_interval` |
| `CP.Split.weight` (private) | [CapoyleasPach.lean 388](../lean/Problem16/Problem16/CapoyleasPach.lean#L388) | yes | `indicator`, `sumBelow` |
| `CP.Split.rect` (private) | [CapoyleasPach.lean 389](../lean/Problem16/Problem16/CapoyleasPach.lean#L389) | yes | `sumBelow`, `CP.Split.weight` |
| `CP.Split.leftSize` (private) | [CapoyleasPach.lean 392](../lean/Problem16/Problem16/CapoyleasPach.lean#L392) | yes | `CP.Split.Diagram`, `CP.Split.rect`, `CP.Split.weight` |
| `CP.Split.rightSize` (private) | [CapoyleasPach.lean 395](../lean/Problem16/Problem16/CapoyleasPach.lean#L395) | yes | `CP.Split.Diagram`, `CP.Split.rect`, `CP.Split.weight` |
| `CP.Split.count_diagram` | [CapoyleasPach.lean 398](../lean/Problem16/Problem16/CapoyleasPach.lean#L398) | yes | `Forward`, `edgeCount`, `indicator`, `sumBelow`, `sum_add`, `sum_congr`, `sum_zero`, `CP.Split.Diagram`, `CP.Split.Vertex`, `CP.Split.forward_diagram`, `CP.Split.label`, `CP.Split.leftSize`, `CP.Split.rect`, `CP.Split.rightSize`, `CP.Split.sum_blocks`, `CP.Split.weight`, `CP.Split.Diagram.graph`, `CP.Split.Diagram.rel` |
| `CP.Split.activeRow` | [CapoyleasPach.lean 417](../lean/Problem16/Problem16/CapoyleasPach.lean#L417) | yes | `CP.Split.Diagram` |
| `CP.Split.activeCol` | [CapoyleasPach.lean 418](../lean/Problem16/Problem16/CapoyleasPach.lean#L418) | yes | `CP.Split.Diagram` |
| `CP.Split.leftChild` | [CapoyleasPach.lean 421](../lean/Problem16/Problem16/CapoyleasPach.lean#L421) | yes | `CP.Split.Diagram`, `CP.Split.activeRow` |
| `CP.Split.rightChild` | [CapoyleasPach.lean 425](../lean/Problem16/Problem16/CapoyleasPach.lean#L425) | yes | `CP.Split.Diagram`, `CP.Split.activeCol` |
| `CP.Split.left_count` (private) | [CapoyleasPach.lean 429](../lean/Problem16/Problem16/CapoyleasPach.lean#L429) | yes | `edgeCount`, `indicator`, `sumBelow`, `CP.Split.Diagram`, `CP.Split.activeRow`, `CP.Split.count_diagram`, `CP.Split.leftChild`, `CP.Split.leftSize`, `CP.Split.rect`, `CP.Split.rightSize`, `CP.Split.weight`, `CP.Split.Diagram.graph` |
| `CP.Split.right_count` (private) | [CapoyleasPach.lean 436](../lean/Problem16/Problem16/CapoyleasPach.lean#L436) | yes | `edgeCount`, `indicator`, `sumBelow`, `CP.Split.Diagram`, `CP.Split.activeCol`, `CP.Split.count_diagram`, `CP.Split.rightChild`, `CP.Split.leftSize`, `CP.Split.rect`, `CP.Split.rightSize`, `CP.Split.weight`, `CP.Split.Diagram.graph` |
| `CP.Split.incidence_antichain` | [CapoyleasPach.lean 443](../lean/Problem16/Problem16/CapoyleasPach.lean#L443) | yes | `Forward`, `Occurs`, `CP.cut_grid_antichain`, `CP.Split.Diagram`, `CP.Split.Vertex`, `CP.Split.forward_diagram`, `CP.Split.label`, `CP.Split.label_a`, `CP.Split.label_b`, `CP.Split.label_p`, `CP.Split.label_q`, `CP.Split.Diagram.graph`, `CP.Split.Diagram.rel` |
| `CP.Split.two_child_count` | [CapoyleasPach.lean 455](../lean/Problem16/Problem16/CapoyleasPach.lean#L455) | yes | `Occurs`, `edgeCount`, `indicator`, `sumBelow`, `sum_congr`, `CP.rank_layer_count`, `CP.Split.Diagram`, `CP.Split.activeCol`, `CP.Split.activeRow`, `CP.Split.count_diagram`, `CP.Split.incidence_antichain`, `CP.Split.leftChild`, `CP.Split.rightChild`, `CP.Split.leftSize`, `CP.Split.left_count`, `CP.Split.rect`, `CP.Split.rightSize`, `CP.Split.right_count`, `CP.Split.weight`, `CP.Split.Diagram.graph` |
| `CP.Split.lift_deep` (private) | [CapoyleasPach.lean 489](../lean/Problem16/Problem16/CapoyleasPach.lean#L489) | yes | `Forward`, `Occurs`, `OrderedGraph`, `forward_bounds`, `Pattern.shape` |
| `CP.Split.left_lifts` | [CapoyleasPach.lean 502](../lean/Problem16/Problem16/CapoyleasPach.lean#L502) | yes | `Forward`, `Occurs`, `forward_bounds`, `CP.Split.Diagram`, `CP.Split.Vertex`, `CP.Split.activeRow`, `CP.Split.forward_diagram`, `CP.Split.label`, `CP.Split.leftChild`, `CP.Split.coordinate_cases`, `CP.Split.label_a`, `CP.Split.label_b`, `CP.Split.label_p`, `CP.Split.label_q`, `CP.Split.lift_deep`, `CP.Split.Diagram.graph`, `CP.Split.Diagram.rel` |
| `CP.Split.projectP` (private) | [CapoyleasPach.lean 523](../lean/Problem16/Problem16/CapoyleasPach.lean#L523) | yes | — |
| `CP.Split.right_lifts` | [CapoyleasPach.lean 525](../lean/Problem16/Problem16/CapoyleasPach.lean#L525) | yes | `Forward`, `Occurs`, `forward_bounds`, `CP.Split.Diagram`, `CP.Split.Vertex`, `CP.Split.activeCol`, `CP.Split.forward_diagram`, `CP.Split.label`, `CP.Split.rightChild`, `CP.Split.coordinate_cases`, `CP.Split.label_a`, `CP.Split.label_b`, `CP.Split.label_p`, `CP.Split.label_q`, `CP.Split.lift_deep`, `CP.Split.projectP`, `CP.Split.Diagram.graph`, `CP.Split.Diagram.rel` |
| `CP.Split.two_child_step` | [CapoyleasPach.lean 554](../lean/Problem16/Problem16/CapoyleasPach.lean#L554) | yes | `Occurs`, `OrderedGraph`, `edgeCount`, `CP.Split.Diagram`, `CP.Split.activeRow`, `CP.Split.leftChild`, `CP.Split.left_lifts`, `CP.Split.rightChild`, `CP.Split.right_lifts`, `CP.Split.two_child_count`, `CP.Split.Diagram.graph` |
| `CP.Split.ofGraph` | [CapoyleasPach.lean 567](../lean/Problem16/Problem16/CapoyleasPach.lean#L567) | yes | `Forward`, `OrderedGraph`, `CP.Split.Diagram` |
| `CP.Split.graph_roundtrip` | [CapoyleasPach.lean 577](../lean/Problem16/Problem16/CapoyleasPach.lean#L577) | yes | `Edge`, `Forward`, `OrderedGraph`, `forward_iff_edge`, `CP.Split.Vertex`, `CP.Split.label`, `CP.Split.ofGraph`, `CP.Split.coordinate_cases`, `CP.Split.label_a`, `CP.Split.label_b`, `CP.Split.label_p`, `CP.Split.label_q`, `CP.Split.Diagram.graph`, `CP.Split.Diagram.rel` |
| `CP.Split.padWrap` (private) | [CapoyleasPach.lean 590](../lean/Problem16/Problem16/CapoyleasPach.lean#L590) | yes | `Edge`, `OrderedGraph` |
| `CP.Split.wrap_mono` (private) | [CapoyleasPach.lean 593](../lean/Problem16/Problem16/CapoyleasPach.lean#L593) | yes | `Edge`, `Forward`, `OrderedGraph`, `edgeCount`, `indicator`, `sumBelow`, `sum_mono`, `CP.Split.padWrap` |
| `CP.Split.wrap_safe` (private) | [CapoyleasPach.lean 604](../lean/Problem16/Problem16/CapoyleasPach.lean#L604) | yes | `Edge`, `Forward`, `Occurs`, `OrderedGraph`, `CP.Split.lift_deep`, `CP.Split.padWrap` |
| `CP.Split.rooted_cut_step` | [CapoyleasPach.lean 616](../lean/Problem16/Problem16/CapoyleasPach.lean#L616) | yes | `Edge`, `Forward`, `Occurs`, `OrderedGraph`, `edgeCount`, `CP.Split.Diagram`, `CP.Split.activeRow`, `CP.Split.graph_roundtrip`, `CP.Split.ofGraph`, `CP.Split.two_child_step`, `CP.Split.padWrap`, `CP.Split.wrap_mono`, `CP.Split.wrap_safe`, `CP.Split.Diagram.graph` |
| `CP.Split.root_without_cut` (private) | [CapoyleasPach.lean 639](../lean/Problem16/Problem16/CapoyleasPach.lean#L639) | yes | `Adj`, `Common`, `Forward`, `OrderedGraph`, `adj_self_false`, `commonCount`, `edgeCount`, `forward_bounds`, `forward_of_adj_lt`, `indicator`, `mergeAdjacent`, `merge_edge_count`, `CP.count_at_most_three` |
| `CP.Split.crossing_bound_by_split` | [CapoyleasPach.lean 665](../lean/Problem16/Problem16/CapoyleasPach.lean#L665) | yes | `Forward`, `Occurs`, `OrderedGraph`, `edgeCount`, `five_vertex_bound`, `mergeAdjacent`, `pattern_lifts`, `CP.Split.rooted_cut_step`, `CP.Split.root_without_cut` |

## LongEdgeBound

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `pairSum` | [LongEdgeBound.lean 8](../lean/Problem16/Problem16/LongEdgeBound.lean#L8) | yes | `sumBelow` |
| `pairSum_add` | [LongEdgeBound.lean 11](../lean/Problem16/Problem16/LongEdgeBound.lean#L11) | yes | `pairSum`, `sumBelow`, `sum_add` |
| `pairSum_congr` | [LongEdgeBound.lean 16](../lean/Problem16/Problem16/LongEdgeBound.lean#L16) | yes | `pairSum`, `sumBelow`, `sum_congr` |
| `sum_single` | [LongEdgeBound.lean 19](../lean/Problem16/Problem16/LongEdgeBound.lean#L19) | yes | `indicator`, `sumBelow` |
| `longCount` | [LongEdgeBound.lean 29](../lean/Problem16/Problem16/LongEdgeBound.lean#L29) | yes | `Forward`, `OrderedGraph`, `indicator`, `pairSum` |
| `diagonal` (private) | [LongEdgeBound.lean 32](../lean/Problem16/Problem16/LongEdgeBound.lean#L32) | yes | `Forward`, `OrderedGraph`, `indicator` |
| `diagonal_count` (private) | [LongEdgeBound.lean 35](../lean/Problem16/Problem16/LongEdgeBound.lean#L35) | yes | `Forward`, `OrderedGraph`, `forward_bounds`, `indicator`, `lengthCount`, `pairSum`, `positions`, `positions_size`, `sumBelow`, `sum_congr`, `sum_single`, `diagonal` |
| `short_add_long` | [LongEdgeBound.lean 45](../lean/Problem16/Problem16/LongEdgeBound.lean#L45) | yes | `Forward`, `OrderedGraph`, `edgeCount`, `forward_bounds`, `indicator`, `lengthCount`, `longCount`, `pairSum`, `pairSum_add`, `pairSum_congr`, `shortCount`, `diagonal`, `diagonal_count` |
| `fillShort` | [LongEdgeBound.lean 67](../lean/Problem16/Problem16/LongEdgeBound.lean#L67) | yes | `Edge`, `OrderedGraph`, `Edge.IsShort` |
| `forward_fill` | [LongEdgeBound.lean 69](../lean/Problem16/Problem16/LongEdgeBound.lean#L69) | yes | `Edge`, `Forward`, `OrderedGraph`, `fillShort`, `Edge.IsShort` |
| `fill_preserves_no_M5` | [LongEdgeBound.lean 82](../lean/Problem16/Problem16/LongEdgeBound.lean#L82) | yes | `Forward`, `Occurs`, `OrderedGraph`, `fillShort`, `forward_fill`, `Pattern.shape` |
| `fill_longCount` | [LongEdgeBound.lean 89](../lean/Problem16/Problem16/LongEdgeBound.lean#L89) | yes | `Forward`, `OrderedGraph`, `fillShort`, `forward_fill`, `indicator`, `longCount`, `pairSum_congr` |
| `fill_lengthCount` | [LongEdgeBound.lean 100](../lean/Problem16/Problem16/LongEdgeBound.lean#L100) | yes | `Forward`, `OrderedGraph`, `fillShort`, `forward_bounds`, `forward_fill`, `indicator`, `lengthCount`, `positions`, `positions_size`, `sumBelow`, `sum_congr`, `sum_threshold` |
| `CapoyleasPach3` | [LongEdgeBound.lean 121](../lean/Problem16/Problem16/LongEdgeBound.lean#L121) | yes | `Occurs`, `OrderedGraph`, `edgeCount` |
| `LongBound3` | [LongEdgeBound.lean 124](../lean/Problem16/Problem16/LongEdgeBound.lean#L124) | yes | `Occurs`, `OrderedGraph`, `longCount` |
| `longBound_of_capoyleasPach` | [LongEdgeBound.lean 127](../lean/Problem16/Problem16/LongEdgeBound.lean#L127) | yes | `CapoyleasPach3`, `LongBound3`, `Occurs`, `OrderedGraph`, `edgeCount`, `fillShort`, `fill_lengthCount`, `fill_longCount`, `fill_preserves_no_M5`, `lengthCount`, `longCount`, `shortCount`, `short_add_long` |
| `six_long_bound` | [LongEdgeBound.lean 136](../lean/Problem16/Problem16/LongEdgeBound.lean#L136) | no | `sum_mono`, `OrderedGraph`, `Occurs`, `longCount`, `Forward`, `Pattern`, `Pattern.shape`, `increasingSix` |
| `capoyleasPach3` | [LongEdgeBound.lean 164](../lean/Problem16/Problem16/LongEdgeBound.lean#L164) | yes | `CapoyleasPach3`, `Occurs`, `OrderedGraph`, `CP.Split.crossing_bound_by_split` |
| `longBound3` | [LongEdgeBound.lean 167](../lean/Problem16/Problem16/LongEdgeBound.lean#L167) | yes | `LongBound3`, `capoyleasPach3`, `longBound_of_capoyleasPach` |

## LowerBound

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `lowerGraph` | [LowerBound.lean 6](../lean/Problem16/Problem16/LowerBound.lean#L6) | yes | `Edge`, `OrderedGraph` |
| `lower_forward` | [LowerBound.lean 8](../lean/Problem16/Problem16/LowerBound.lean#L8) | yes | `Edge`, `Forward`, `lowerGraph` |
| `lower_avoids_weak` | [LowerBound.lean 16](../lean/Problem16/Problem16/LowerBound.lean#L16) | yes | `AvoidWeak`, `Forward`, `Realizes`, `WeakShape`, `lowerGraph`, `lower_forward`, `weakShape_iff_patterns`, `Pattern.shape` |
| `lower_avoids_strong` | [LowerBound.lean 22](../lean/Problem16/Problem16/LowerBound.lean#L22) | yes | `AvoidStrong`, `avoidWeak_implies_avoidStrong`, `lowerGraph`, `lower_avoids_weak` |
| `initial_clique_count` (private) | [LowerBound.lean 25](../lean/Problem16/Problem16/LowerBound.lean#L25) | yes | `Forward`, `indicator`, `lowerGraph`, `matrixCount`, `sumBelow`, `sum_congr` |
| `lower_edge_count` | [LowerBound.lean 36](../lean/Problem16/Problem16/LowerBound.lean#L36) | yes | `Adj`, `Forward`, `edgeCount`, `indicator`, `lowerGraph`, `matrixCount`, `matrix_append`, `sumBelow`, `sum_congr`, `sum_threshold`, `initial_clique_count` |
| `lower_witness` | [LowerBound.lean 60](../lean/Problem16/Problem16/LowerBound.lean#L60) | no | `lower_avoids_weak`, `lower_avoids_strong`, `lower_edge_count`, `OrderedGraph`, `AvoidWeak`, `AvoidStrong`, `edgeCount`, `lowerGraph` |

## MainTheorem

| Declaration | Source | Reachable | Other declarations in the index |
|---|---|---|---|
| `caseA_upper` | [MainTheorem.lean 6](../lean/Problem16/Problem16/MainTheorem.lean#L6) | yes | `AvoidStrong`, `LongBound3`, `Occurs`, `OrderedGraph`, `avoidStrong_iff`, `edgeCount`, `longCount`, `shortCount`, `short_add_long` |
| `upper_induction` (private) | [MainTheorem.lean 15](../lean/Problem16/Problem16/MainTheorem.lean#L15) | yes | `Adj`, `AvoidStrong`, `LongBound3`, `OrderedGraph`, `caseA_upper`, `commonCount`, `edgeCount`, `five_vertex_bound`, `lengthCount`, `mergeAdjacent`, `merge_loss_le_two`, `selected_merge_no_internal`, `shortCount`, `strong_short_bounds` |
| `strong_upper_of_longBound` | [MainTheorem.lean 36](../lean/Problem16/Problem16/MainTheorem.lean#L36) | yes | `AvoidStrong`, `LongBound3`, `OrderedGraph`, `edgeCount`, `merge_preserves_strong`, `upper_induction` |
| `weak_upper_of_longBound` | [MainTheorem.lean 41](../lean/Problem16/Problem16/MainTheorem.lean#L41) | yes | `AvoidWeak`, `LongBound3`, `OrderedGraph`, `avoidWeak_implies_avoidStrong`, `edgeCount`, `merge_preserves_weak`, `upper_induction` |
| `IsMaximumSize` | [MainTheorem.lean 47](../lean/Problem16/Problem16/MainTheorem.lean#L47) | yes | `OrderedGraph`, `edgeCount` |
| `strong_maximum_of_longBound` | [MainTheorem.lean 50](../lean/Problem16/Problem16/MainTheorem.lean#L50) | yes | `AvoidStrong`, `IsMaximumSize`, `LongBound3`, `OrderedGraph`, `edgeCount`, `lowerGraph`, `lower_avoids_strong`, `lower_edge_count`, `strong_upper_of_longBound` |
| `weak_maximum_of_longBound` | [MainTheorem.lean 55](../lean/Problem16/Problem16/MainTheorem.lean#L55) | yes | `AvoidWeak`, `IsMaximumSize`, `LongBound3`, `OrderedGraph`, `edgeCount`, `lowerGraph`, `lower_avoids_weak`, `lower_edge_count`, `weak_upper_of_longBound` |
| `maxima_of_capoyleasPach` | [MainTheorem.lean 61](../lean/Problem16/Problem16/MainTheorem.lean#L61) | yes | `AvoidStrong`, `AvoidWeak`, `IsMaximumSize`, `longBound3`, `strong_maximum_of_longBound`, `weak_maximum_of_longBound` |
| `six_maxima` | [MainTheorem.lean 67](../lean/Problem16/Problem16/MainTheorem.lean#L67) | no | `six_long_bound`, `avoidStrong_iff`, `short_add_long`, `strong_short_bounds`, `selected_merge_no_internal`, `merge_loss_le_two`, `five_vertex_bound`, `lower_witness` |
