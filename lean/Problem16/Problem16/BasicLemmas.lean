import Problem16.ForbiddenPatterns

namespace Problem16

variable {n : Nat} {G : OrderedGraph n}

theorem edge_length_cases (e : Edge n) : e.length = 1 ∨ e.length = 2 ∨ e.IsLong := by
  by_cases h₁ : e.length = 1
  · exact Or.inl h₁
  by_cases h₂ : e.length = 2
  · exact Or.inr (Or.inl h₂)
  exact Or.inr (Or.inr (e.isLong_iff_not_isShort.mpr (fun h => h.elim h₁ h₂)))

/-- The first k positions supply actual witnesses, in strictly increasing order. -/
theorem ordered_sample {P : Nat → Prop} {k : Nat} (hk : k ≤ (positions n P).length) :
    ∃ x : Fin k → Nat, (∀ i, P (x i)) ∧ (∀ i j, i < j → x i < x j) := by
  let xs := positions n P
  have bound (i : Fin k) : i.val < xs.length := Nat.lt_of_lt_of_le i.isLt hk
  refine ⟨fun i => xs[i.val]'(bound i), fun i => ?_, fun i j hij => ?_⟩
  · exact (mem_positions.mp (List.getElem_mem (h := bound i))).2
  · exact (List.pairwise_iff_getElem.mp (positions_sorted P)) _ _ (bound i) (bound j) hij

theorem rejectM1 (h : AvoidStrong G) {a A b B c C : Nat}
    (ha : Forward G a A) (hb : Forward G b B) (hc : Forward G c C) :
    A < b → B < c → False := by
  intro h₁ h₂
  apply (avoidStrong_iff.mp h).1
  refine ⟨a,A,b,B,c,C,ha,hb,hc,?_⟩
  have hA := (forward_bounds ha).1
  have hB := (forward_bounds hb).1
  have hC := (forward_bounds hc).1
  change increasingSix a A b B c C
  unfold increasingSix
  omega

theorem rejectM2 (h : AvoidStrong G) {a A b B c C : Nat}
    (ha : Forward G a A) (hb : Forward G b B) (hc : Forward G c C) :
    A < b → b < c → c < B → B < C → False := by
  intro h₁ h₂ h₃ h₄
  apply (avoidStrong_iff.mp h).2.1
  refine ⟨a,A,b,B,c,C,ha,hb,hc,?_⟩
  have hA := (forward_bounds ha).1
  have hB := (forward_bounds hb).1
  have hC := (forward_bounds hc).1
  change increasingSix a A b c B C
  unfold increasingSix
  omega

theorem rejectM3 (h : AvoidStrong G) {a A b B c C : Nat}
    (ha : Forward G a A) (hb : Forward G b B) (hc : Forward G c C) :
    a < b → b < A → A < B → B < c → False := by
  intro h₁ h₂ h₃ h₄
  apply (avoidStrong_iff.mp h).2.2.1
  refine ⟨a,A,b,B,c,C,ha,hb,hc,?_⟩
  have hA := (forward_bounds ha).1
  have hB := (forward_bounds hb).1
  have hC := (forward_bounds hc).1
  change increasingSix a b A B c C
  unfold increasingSix
  omega

theorem unit_count_le_four (h : AvoidStrong G) : lengthCount G 1 ≤ 4 := by
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨x, edge, inc⟩ := ordered_sample (k := 5) (P := fun i => Forward G i (i+1)) many
  have h01 := inc 0 1 (by decide)
  have h12 := inc 1 2 (by decide)
  have h23 := inc 2 3 (by decide)
  have h34 := inc 3 4 (by decide)
  exact rejectM1 h (edge 0) (edge 2) (edge 4) (by omega) (by omega)

/-- Five starts force separated edges, or a crossing pair and a separated edge. -/
theorem two_step_count_le_four (h : AvoidStrong G) : lengthCount G 2 ≤ 4 := by
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨x, edge, inc⟩ := ordered_sample (k := 5) (P := fun i => Forward G i (i+2)) many
  have h01 := inc 0 1 (by decide)
  have h12 := inc 1 2 (by decide)
  have h23 := inc 2 3 (by decide)
  have h34 := inc 3 4 (by decide)
  by_cases leftGap : x 0 + 2 < x 2
  · by_cases rightGap : x 2 + 2 < x 4
    · exact rejectM1 h (edge 0) (edge 2) (edge 4) leftGap rightGap
    · exact rejectM2 h (edge 0) (edge 3) (edge 4) (by omega) h34 (by omega) (by omega)
  · exact rejectM3 h (edge 0) (edge 1) (edge 4) h01 (by omega) (by omega) (by omega)

theorem strong_short_bounds (h : AvoidStrong G) :
    lengthCount G 1 ≤ 4 ∧ lengthCount G 2 ≤ 4 ∧ shortCount G ≤ 8 := by
  have h₁ := unit_count_le_four h
  have h₂ := two_step_count_le_four h
  exact ⟨h₁, h₂, Nat.add_le_add h₁ h₂⟩

theorem weak_short_bounds (h : AvoidWeak G) :
    lengthCount G 1 ≤ 4 ∧ lengthCount G 2 ≤ 4 ∧ shortCount G ≤ 8 :=
  strong_short_bounds (avoidWeak_implies_avoidStrong h)

/-- The four unit-edge starts form a run of four or two runs of two. -/
theorem four_units_pair_up (h : AvoidStrong G) (four : lengthCount G 1 = 4) :
    ∃ a c, a+1 < c ∧ positions n (fun i => Forward G i (i+1)) = [a,a+1,c,c+1] := by
  let starts := positions n (fun i => Forward G i (i+1))
  have len : starts.length = 4 := four
  have sorted : starts.Pairwise (· < ·) := positions_sorted _
  have edges (x : Nat) (hx : x ∈ starts) := (mem_positions.mp hx).2
  change ∃ a c, a+1 < c ∧ starts = _
  match starts, len, sorted, edges with
  | [a,b,c,d], _, hs, he =>
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    have hs' := (List.pairwise_cons.mp hs).2
    have hbc := (List.pairwise_cons.mp hs').1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp hs').2).1 d (by simp)
    have ea := he a (by simp)
    have eb := he b (by simp)
    have ec := he c (by simp)
    have ed := he d (by simp)
    have leftPair : b = a+1 := by
      apply Classical.byContradiction
      intro hn
      exact rejectM1 h ea eb ed (by omega) (by omega)
    have rightPair : d = c+1 := by
      apply Classical.byContradiction
      intro hn
      exact rejectM1 h ea ec ed (by omega) (by omega)
    exact ⟨a,c,by omega,by simp [leftPair,rightPair]⟩

def FourRun (G : OrderedGraph n) (p : Nat) : Prop :=
  ∀ i : Nat, i < 4 → Forward G (p+i) (p+i+1)

theorem two_step_window (h : AvoidStrong G) {p x : Nat} (run : FourRun G p)
    (e : Forward G x (x+2)) : p ≤ x+1 ∧ x ≤ p+3 := by
  have left := rejectM1 h e (run 1 (by decide)) (run 3 (by decide))
  have right := rejectM1 h (run 0 (by decide)) (run 2 (by decide)) e
  constructor
  · apply Nat.le_of_not_lt
    intro tooFar
    exact left (by omega) (by omega)
  · apply Nat.le_of_not_lt
    intro tooFar
    exact right (by omega) (by omega)

theorem four_run_two_step_le_three (h : AvoidStrong G) {p : Nat} (run : FourRun G p) :
    lengthCount G 2 ≤ 3 := by
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨x, edge, inc⟩ := ordered_sample (k := 4) (P := fun i => Forward G i (i+2)) many
  have h01 := inc 0 1 (by decide)
  have h12 := inc 1 2 (by decide)
  have h23 := inc 2 3 (by decide)
  have low := (two_step_window h run (edge 0)).1
  have high := (two_step_window h run (edge 3)).2
  by_cases leftPair : x 1 ≤ p
  · exact rejectM3 h (edge 0) (edge 1) (run 3 (by decide)) h01 (by omega) (by omega) (by omega)
  · exact rejectM2 h (run 0 (by decide)) (edge 2) (edge 3) (by omega) h23 (by omega) (by omega)

theorem four_run_short_le_seven (h : AvoidStrong G) {p : Nat} (run : FourRun G p) :
    shortCount G ≤ 7 := Nat.add_le_add (unit_count_le_four h) (four_run_two_step_le_three h run)

theorem forward_of_adj_lt {x y : Nat} (hxy : x < y) (h : Adj G x y) : Forward G x y := by
  rcases h with h | h
  · exact h
  · exact False.elim (Nat.lt_asymm hxy (forward_bounds h).1)

/-- The two outer witness edges suffice; only their inner ends delimit the gap. -/
structure MergeGap (G : OrderedGraph n) where
  l : Nat
  p : Nat
  q : Nat
  r : Nat
  space : p+2 < q
  leftEdge : Forward G l p
  rightEdge : Forward G q r

theorem middle_independent (h : AvoidStrong G) (g : MergeGap G) {x y : Nat}
    (px : g.p < x) (xq : x < g.q) (py : g.p < y) (yq : y < g.q) : ¬ Adj G x y := by
  rintro (e | e)
  · exact rejectM1 h g.leftEdge e g.rightEdge px yq
  · exact rejectM1 h g.leftEdge e g.rightEdge py xq

def Common (G : OrderedGraph n) (u v x : Nat) : Prop := Adj G u x ∧ Adj G v x

noncomputable def commonCount (G : OrderedGraph n) (u v : Nat) : Nat :=
  (positions n (Common G u v)).length

theorem common_neighbor_outside (h : AvoidStrong G) (g : MergeGap G) {x : Nat}
    (hx : Common G (g.p+1) (g.p+2) x) : x ≤ g.p ∨ g.q ≤ x := by
  have space := g.space
  by_cases left : x ≤ g.p
  · exact Or.inl left
  by_cases right : g.q ≤ x
  · exact Or.inr right
  exact False.elim (middle_independent h g (x := g.p+1) (by omega) (by omega)
    (by omega) (by omega) hx.1)

theorem at_most_one_left (h : AvoidStrong G) (g : MergeGap G) {x y : Nat} (xy : x < y)
    (yp : y ≤ g.p) (hx : Common G (g.p+1) (g.p+2) x)
    (hy : Common G (g.p+1) (g.p+2) y) : False := by
  have xu := forward_of_adj_lt (by omega : x < g.p+1) (Or.symm hx.1)
  have yv := forward_of_adj_lt (by omega : y < g.p+2) (Or.symm hy.2)
  exact rejectM3 h xu yv g.rightEdge xy (by omega) (by omega) g.space

theorem at_most_one_right (h : AvoidStrong G) (g : MergeGap G) {x y : Nat} (xy : x < y)
    (qx : g.q ≤ x) (hx : Common G (g.p+1) (g.p+2) x)
    (hy : Common G (g.p+1) (g.p+2) y) : False := by
  have space := g.space
  have ux := forward_of_adj_lt (by omega : g.p+1 < x) hx.1
  have vy := forward_of_adj_lt (by omega : g.p+2 < y) hy.2
  exact rejectM2 h g.leftEdge ux vy (by omega) (by omega) (by omega) xy

theorem merge_local_strong (h : AvoidStrong G) (g : MergeGap G) :
    ¬ Adj G (g.p+1) (g.p+2) ∧ commonCount G (g.p+1) (g.p+2) ≤ 2 := by
  have space := g.space
  refine ⟨middle_independent h g (by omega) (by omega) (by omega) space, ?_⟩
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨x, common, inc⟩ := ordered_sample (k := 3) (P := Common G (g.p+1) (g.p+2)) many
  rcases common_neighbor_outside h g (common 1) with left | right
  · exact at_most_one_left h g (inc 0 1 (by decide)) left (common 0) (common 1)
  · exact at_most_one_right h g (inc 1 2 (by decide)) right (common 1) (common 2)

theorem merge_local_weak (h : AvoidWeak G) (g : MergeGap G) :
    ¬ Adj G (g.p+1) (g.p+2) ∧ commonCount G (g.p+1) (g.p+2) ≤ 2 :=
  merge_local_strong (avoidWeak_implies_avoidStrong h) g

/-- Eight short edges force a gap with the required outer witnesses. -/
theorem gap_of_many_short (h : AvoidStrong G) (many : 7 < shortCount G) : Nonempty (MergeGap G) := by
  have counts := strong_short_bounds h
  unfold shortCount at many
  have four : lengthCount G 1 = 4 := by omega
  obtain ⟨a,c,ac,starts⟩ := four_units_pair_up h four
  have unitAt (i : Nat) (hi : i ∈ [a,a+1,c,c+1]) : Forward G i (i+1) := by
    exact (mem_positions.mp (starts ▸ hi : i ∈ positions n (fun j => Forward G j (j+1)))).2
  by_cases adjacent : c = a+2
  · have run : FourRun G a := by
      intro i hi
      apply unitAt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have few := four_run_short_le_seven h run
    unfold shortCount at few
    omega
  · exact ⟨⟨a,a+1,c+1,c+1+1,by omega,unitAt a (by simp),unitAt (c+1) (by simp)⟩⟩

theorem strong_merge_pair_of_many_short (h : AvoidStrong G) (many : 7 < shortCount G) :
    ∃ u : Nat, u+1 < n ∧ ¬ Adj G u (u+1) ∧ commonCount G u (u+1) ≤ 2 := by
  obtain ⟨g⟩ := gap_of_many_short h many
  have bound := forward_bounds g.rightEdge
  have space := g.space
  exact ⟨g.p+1,by omega,merge_local_strong h g⟩

theorem weak_merge_pair_of_many_short (h : AvoidWeak G) (many : 7 < shortCount G) :
    ∃ u : Nat, u+1 < n ∧ ¬ Adj G u (u+1) ∧ commonCount G u (u+1) ≤ 2 :=
  strong_merge_pair_of_many_short (avoidWeak_implies_avoidStrong h) many

/-- Identify u and u+1, leaving the order on other vertices intact. -/
def collapseIndex (u i : Nat) : Nat := if i ≤ u then i else i-1

theorem lt_of_collapse_lt {u i j : Nat} (h : collapseIndex u i < collapseIndex u j) : i < j := by
  unfold collapseIndex at h
  split at h <;> split at h <;> omega

/-- A graph on n+1 vertices becomes a graph on n vertices. Both u and u+1 exist. -/
def mergeAdjacent (G : OrderedGraph (n+1)) (u : Fin n) : OrderedGraph n :=
  fun e => ∃ i j, Forward G i j ∧ collapseIndex u.val i = e.left.val ∧
    collapseIndex u.val j = e.right.val

theorem pattern_lifts (p : Pattern) {G : OrderedGraph (n+1)} (u : Fin n)
    (h : Occurs (mergeAdjacent G u) p) : Occurs G p := by
  obtain ⟨a,A,b,B,c,C,ea,eb,ec,shape⟩ := h
  have liftEdge {s t : Nat} (e : Forward (mergeAdjacent G u) s t) :
      ∃ i j, Forward G i j ∧ collapseIndex u.val i = s ∧ collapseIndex u.val j = t := by
    obtain ⟨edge,he,rfl,rfl⟩ := e
    exact he
  obtain ⟨a',A',ha,rfl,rfl⟩ := liftEdge ea
  obtain ⟨b',B',hb,rfl,rfl⟩ := liftEdge eb
  obtain ⟨c',C',hc,rfl,rfl⟩ := liftEdge ec
  refine ⟨a',A',b',B',c',C',ha,hb,hc,?_⟩
  cases p <;> obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := shape <;>
    exact ⟨lt_of_collapse_lt h₁, lt_of_collapse_lt h₂, lt_of_collapse_lt h₃,
      lt_of_collapse_lt h₄, lt_of_collapse_lt h₅⟩

theorem merge_preserves_strong {G : OrderedGraph (n+1)} (u : Fin n) (h : AvoidStrong G) :
    AvoidStrong (mergeAdjacent G u) := by
  obtain ⟨h₁,h₂,h₃,h₅⟩ := avoidStrong_iff.mp h
  exact avoidStrong_iff.mpr ⟨fun e => h₁ (pattern_lifts _ u e), fun e => h₂ (pattern_lifts _ u e),
    fun e => h₃ (pattern_lifts _ u e), fun e => h₅ (pattern_lifts _ u e)⟩

theorem merge_preserves_weak {G : OrderedGraph (n+1)} (u : Fin n) (h : AvoidWeak G) :
    AvoidWeak (mergeAdjacent G u) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := avoidWeak_iff.mp h
  exact avoidWeak_iff.mpr ⟨fun e => h₁ (pattern_lifts _ u e), fun e => h₂ (pattern_lifts _ u e),
    fun e => h₃ (pattern_lifts _ u e), fun e => h₄ (pattern_lifts _ u e),
    fun e => h₅ (pattern_lifts _ u e)⟩

theorem adj_merge_iff {G : OrderedGraph (n+1)} (u : Fin n) {s t : Nat}
    (hs : s < n) (ht : t < n) (hne : s ≠ t) :
    Adj (mergeAdjacent G u) s t ↔
      ∃ i j, Adj G i j ∧ collapseIndex u.val i = s ∧ collapseIndex u.val j = t := by
  constructor
  · rintro (⟨e,he,rfl,rfl⟩ | ⟨e,he,rfl,rfl⟩)
    · obtain ⟨i,j,ij,hi,hj⟩ := he
      exact ⟨i,j,Or.inl ij,hi,hj⟩
    · obtain ⟨j,i,ji,hj,hi⟩ := he
      exact ⟨i,j,Or.inr ji,hi,hj⟩
  · rintro ⟨i,j,ij,hi,hj⟩
    by_cases st : s < t
    · have ord := lt_of_collapse_lt (hi ▸ hj ▸ st : collapseIndex u.val i < collapseIndex u.val j)
      exact Or.inl ⟨⟨⟨s,hs⟩,⟨t,ht⟩,st⟩,⟨i,j,forward_of_adj_lt ord ij,hi,hj⟩,rfl,rfl⟩
    · have ts : t < s := by omega
      have ord := lt_of_collapse_lt (hj ▸ hi ▸ ts : collapseIndex u.val j < collapseIndex u.val i)
      exact Or.inr ⟨⟨⟨t,ht⟩,⟨s,hs⟩,ts⟩,⟨j,i,forward_of_adj_lt ord (Or.symm ij),hj,hi⟩,rfl,rfl⟩

theorem collapse_fiber (u i j : Nat) :
    collapseIndex u i = collapseIndex u j ↔
      i = j ∨ (i = u ∨ i = u+1) ∧ (j = u ∨ j = u+1) := by
  unfold collapseIndex
  split <;> split <;> omega

theorem merged_neighbors_union {G : OrderedGraph (n+1)} (u : Fin n) (x : Fin (n+1))
    (hu : x.val ≠ u.val) (hv : x.val ≠ u.val+1) :
    Adj (mergeAdjacent G u) u.val (collapseIndex u.val x.val) ↔
      Adj G u.val x.val ∨ Adj G (u.val+1) x.val := by
  have xBound := x.isLt
  have uBound := u.isLt
  have small : collapseIndex u.val x.val < n := by unfold collapseIndex; split <;> omega
  have diff : u.val ≠ collapseIndex u.val x.val := by unfold collapseIndex; split <;> omega
  have first : collapseIndex u.val u.val = u.val := by simp [collapseIndex]
  have second : collapseIndex u.val (u.val+1) = u.val := by simp [collapseIndex]
  rw [adj_merge_iff u uBound small diff]
  constructor
  · rintro ⟨i,j,ij,hi,hj⟩
    have fi := (collapse_fiber u.val i u.val).mp (hi.trans first.symm)
    have fj := (collapse_fiber u.val j x.val).mp hj
    have same : j = x.val := fj.resolve_right (fun h => h.2.elim hu hv)
    rcases same with rfl
    rcases fi with eq | ⟨eq | eq,_⟩ <;> subst i <;> first | exact Or.inl ij | exact Or.inr ij
  · rintro (h | h)
    · exact ⟨u.val,x.val,h,first,rfl⟩
    · exact ⟨u.val+1,x.val,h,second,rfl⟩

noncomputable def indicator (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

/-- At each outside vertex, exactly one incidence is lost iff it is a common neighbor. -/
theorem local_incidence_loss {G : OrderedGraph (n+1)} (u : Fin n) (x : Fin (n+1))
    (hu : x.val ≠ u.val) (hv : x.val ≠ u.val+1) :
    indicator (Adj G u.val x.val) + indicator (Adj G (u.val+1) x.val) =
      indicator (Adj (mergeAdjacent G u) u.val (collapseIndex u.val x.val)) +
      indicator (Common G u.val (u.val+1) x.val) := by
  classical
  rw [propext (merged_neighbors_union u x hu hv)]
  by_cases h₁ : Adj G u.val x.val <;> by_cases h₂ : Adj G (u.val+1) x.val <;>
    simp [indicator, Common, h₁, h₂]

end Problem16
