import Problem16.BasicLemmas

namespace Problem16

/-- Sum over the zero-based interval [0,k). -/
def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => sumBelow k f + f k

theorem sum_congr {k : Nat} {f g : Nat → Nat} (h : ∀ i, i < k → f i = g i) :
    sumBelow k f = sumBelow k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumBelow]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sum_add (k : Nat) (f g : Nat → Nat) :
    sumBelow k (fun i => f i + g i) = sumBelow k f + sumBelow k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumBelow, ih]; omega

theorem sum_zero (k : Nat) : sumBelow k (fun _ => 0) = 0 := by
  induction k <;> simp_all [sumBelow]

theorem positions_size (k : Nat) (P : Nat → Prop) :
    (positions k P).length = sumBelow k (fun i => indicator (P i)) := by
  classical
  induction k with
  | zero => simp [positions, sumBelow]
  | succ k ih =>
    unfold positions at *
    rw [List.range_succ]
    by_cases h : P k <;> simp [List.filter_append, h, ih, indicator, sumBelow]

/-- Skip the coordinate t, identifying the remaining interval with a shorter one. -/
def skipPos (t i : Nat) := if i < t then i else i+1

theorem sum_delete (k t : Nat) (ht : t ≤ k) (f : Nat → Nat) :
    sumBelow (k+1) f = f t + sumBelow k (fun i => f (skipPos t i)) := by
  induction k with
  | zero => have : t = 0 := by omega
            simp [this,sumBelow]
  | succ k ih =>
    by_cases top : t = k+1
    · subst t
      have eq := sum_congr (k := k+1) (f := fun i => f (skipPos (k+1) i)) (g := f)
        (fun i hi => by simp [skipPos,hi])
      change sumBelow (k+1) f + f (k+1) = _
      omega
    · have small : t ≤ k := by omega
      have eq := ih small
      change sumBelow (k+1) f + f (k+1) = f t +
        (sumBelow k (fun i => f (skipPos t i)) + f (skipPos t k))
      simp only [skipPos, if_neg (show ¬ k < t by omega)] at *
      omega

variable {n : Nat}

/-- Each edge contributes once, in its increasing orientation. -/
noncomputable def matrixCount (G : OrderedGraph n) (k : Nat) (v : Nat → Nat) :=
  sumBelow k (fun i => sumBelow k (fun j => indicator (Forward G (v i) (v j))))

noncomputable def edgeCount (G : OrderedGraph n) := matrixCount G n id

theorem adj_self_false (G : OrderedGraph n) (a : Nat) : ¬ Adj G a a := by
  rintro (e|e) <;> exact Nat.lt_irrefl _ (forward_bounds e).1

theorem orientations (G : OrderedGraph n) (a b : Nat) :
    indicator (Forward G a b) + indicator (Forward G b a) = indicator (Adj G a b) := by
  classical
  by_cases h : Forward G a b <;> by_cases j : Forward G b a
  · exact False.elim (Nat.lt_asymm (forward_bounds h).1 (forward_bounds j).1)
  all_goals simp [indicator, Adj, h, j]

/-- Remove one row and column; the removed diagonal entry vanishes. -/
theorem matrix_delete (G : OrderedGraph n) (k t : Nat) (ht : t ≤ k) (v : Nat → Nat) :
    matrixCount G (k+1) v = matrixCount G k (fun i => v (skipPos t i)) +
      sumBelow k (fun i => indicator (Adj G (v t) (v (skipPos t i)))) := by
  let f := fun i j => indicator (Forward G (v i) (v j))
  change sumBelow (k+1) (fun i => sumBelow (k+1) (f i)) = _
  rw [sum_delete k t ht, sum_delete k t ht (f t)]
  have diag : f t t = 0 := by
    have hn : ¬ Forward G (v t) (v t) := fun e => Nat.lt_irrefl _ (forward_bounds e).1
    simp [f, indicator, hn]
  have rows := sum_congr (k := k) (fun i _ => sum_delete k t ht (f (skipPos t i)))
  rw [rows, sum_add, diag, Nat.zero_add]
  have both := sum_congr (k := k) (fun i _ => orientations G (v t) (v (skipPos t i)))
  rw [sum_add] at both
  change _ = sumBelow k (fun i => sumBelow k (fun j => f (skipPos t i) (skipPos t j))) + _
  change sumBelow k (fun i => f t (skipPos t i)) + sumBelow k (fun i => f (skipPos t i) t) = _ at both
  omega

/-- Coordinate of the ith external vertex in the original (two larger) interval. -/
def outsidePos (t i : Nat) := skipPos t (skipPos t i)

theorem outside_coordinates (t i : Nat) :
    outsidePos t i ≠ t ∧ outsidePos t i ≠ t+1 ∧
      collapseIndex t (outsidePos t i) = skipPos t i ∧ outsidePos t i ≤ i+2 ∧
      skipPos t i ≤ i+1 := by
  by_cases h : i < t
  · simp [outsidePos,skipPos,collapseIndex,h,Nat.le_of_lt h]; omega
  · have h₁ : ¬ i+1 < t := by omega
    have h₂ : ¬ i+1+1 ≤ t := by omega
    simp [outsidePos,skipPos,collapseIndex,h,h₁,h₂]; omega

theorem skip_order (t i j : Nat) : skipPos t i < skipPos t j ↔ i < j := by
  unfold skipPos
  split <;> split <;> omega

theorem outside_forward {m : Nat} (G : OrderedGraph (m+2)) (u : Fin (m+1))
    {i j : Nat} (hi : i < m) (hj : j < m) :
    Forward G (outsidePos u i) (outsidePos u j) ↔
    Forward (mergeAdjacent G u) (skipPos u i) (skipPos u j) := by
  obtain ⟨ia,ib,ic,_,ir⟩ := outside_coordinates u i
  obtain ⟨ja,jb,jc,_,jr⟩ := outside_coordinates u j
  constructor
  · intro e
    have ord := (skip_order u _ _).mp (forward_bounds e).1
    exact ⟨⟨⟨skipPos u i,Nat.lt_of_le_of_lt ir (by omega)⟩,⟨skipPos u j,Nat.lt_of_le_of_lt jr (by omega)⟩,ord⟩,⟨_,_,e,ic,jc⟩,rfl,rfl⟩
  · rintro ⟨f,pre,hl,hr⟩
    obtain ⟨a,b,e,ha,hb⟩ := pre
    have left := (collapse_fiber u a (outsidePos u i)).mp ((ha.trans hl).trans ic.symm)
    have right := (collapse_fiber u b (outsidePos u j)).mp ((hb.trans hr).trans jc.symm)
    rw [left.resolve_right (fun h => h.2.elim ia ib),right.resolve_right (fun h => h.2.elim ja jb)] at e
    exact e

/-- Exact count, including the internal edge when present. -/
theorem merge_edge_count {n : Nat} (G : OrderedGraph (n+1)) (u : Fin n) :
    edgeCount G = edgeCount (mergeAdjacent G u) + commonCount G u (u.val+1) +
      indicator (Adj G u (u.val+1)) := by
  cases n with
  | zero => exact Fin.elim0 u
  | succ m =>
    let t := u.val
    have ht : t ≤ m := Nat.le_of_lt_succ u.isLt
    let H := mergeAdjacent G u
    let s := skipPos t
    let x := outsidePos t
    have st : s t = t+1 := by simp [s, skipPos]
    have first := matrix_delete G (m+1) t (by omega) id
    have second := matrix_delete G m t ht s
    have third := matrix_delete H m t ht id
    change edgeCount G = matrixCount G (m+1) s +
      sumBelow (m+1) (fun i => indicator (Adj G t (s i))) at first
    change matrixCount G (m+1) s = matrixCount G m x +
      sumBelow m (fun i => indicator (Adj G (s t) (x i))) at second
    rw [st] at second
    change edgeCount H = matrixCount H m s + sumBelow m (fun i => indicator (Adj H t (s i))) at third
    have splitRow := sum_delete m t ht (fun i => indicator (Adj G t (s i)))
    change _ = indicator (Adj G t (s t)) + sumBelow m (fun i => indicator (Adj G t (x i))) at splitRow
    rw [st] at splitRow
    have external : matrixCount G m x = matrixCount H m s := by
      apply sum_congr
      intro i hi
      apply sum_congr
      intro j hj
      rw [propext (outside_forward G u hi hj)]
    have loss := sum_congr (k := m) (f := fun i => indicator (Adj G t (x i)) +
        indicator (Adj G (t+1) (x i))) (g := fun i => indicator (Adj H t (s i)) +
        indicator (Common G t (t+1) (x i))) (by
          intro i hi
          obtain ⟨ha,hb,hc,hd,_⟩ := outside_coordinates t i
          have loc := local_incidence_loss (G := G) u ⟨x i,by change outsidePos t i < m+2; omega⟩ ha hb
          change collapseIndex u.val (x i) = s i at hc
          dsimp only
          rw [← hc]
          exact loc)
    rw [sum_add,sum_add] at loss
    let P := Common G t (t+1)
    have noFirst : ¬ P t := fun h => adj_self_false G t h.1
    have noSecond : ¬ P (t+1) := fun h => adj_self_false G (t+1) h.2
    have common : commonCount G t (t+1) = sumBelow m (fun i => indicator (P (x i))) := by
      change (positions (m+2) P).length = _
      rw [positions_size, sum_delete (m+1) t (by omega)]
      rw [sum_delete m t ht]
      simp [x,s,outsidePos,skipPos,indicator,noFirst,noSecond]
    change edgeCount G = edgeCount H + commonCount G t (t+1) + indicator (Adj G t (t+1))
    change _ = _ + sumBelow m (fun i => indicator (P (x i))) at loss
    omega

theorem merge_loss_le_two {n : Nat} (G : OrderedGraph (n+1)) (u : Fin n)
    (noEdge : ¬ Adj G u (u.val+1)) (few : commonCount G u (u.val+1) ≤ 2) :
    edgeCount G ≤ edgeCount (mergeAdjacent G u) + 2 := by
  rw [merge_edge_count G u]
  simp [indicator,noEdge]
  omega

theorem sum_mono {k : Nat} {f g : Nat → Nat} (h : ∀ i, i < k → f i ≤ g i) :
    sumBelow k f ≤ sumBelow k g := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem five_vertex_bound (G : OrderedGraph 5) : edgeCount G ≤ 10 := by
  calc
    _ ≤ sumBelow 5 (fun i => sumBelow 5 (fun j => indicator (i < j))) := by
      apply sum_mono
      intro i _
      apply sum_mono
      intro j _
      by_cases e : Forward G i j
      · simp [indicator,e,(forward_bounds e).1]
      · simp [indicator,e]
    _ = 10 := by simp (config := {decide := true}) [sumBelow,indicator]

theorem matrix_append (G : OrderedGraph n) (k : Nat) :
    matrixCount G (k+1) id = matrixCount G k id + sumBelow k (fun i => indicator (Adj G k i)) := by
  have del := matrix_delete G k k (Nat.le_refl _) id
  rw [del]
  congr 1
  · apply sum_congr
    intro i hi
    apply sum_congr
    intro j hj
    simp [skipPos,hi,hj]
  · apply sum_congr
    intro i hi
    simp [skipPos,hi]

/-- In the eight-short-edge branch the internal edge is separately excluded. -/
theorem selected_merge_no_internal {n : Nat} (G : OrderedGraph (n+1)) (h : AvoidStrong G)
    (eight : shortCount G = 8) :
    ∃ u : Fin n, ¬ Adj G u (u.val+1) ∧ commonCount G u (u.val+1) ≤ 2 ∧
      edgeCount G = edgeCount (mergeAdjacent G u) + commonCount G u (u.val+1) := by
  obtain ⟨t,ht,missing,few⟩ := strong_merge_pair_of_many_short h (by omega)
  let u : Fin n := ⟨t,by omega⟩
  refine ⟨u,missing,few,?_⟩
  simpa [u,indicator,missing] using merge_edge_count G u

theorem sum_threshold (k b : Nat) :
    sumBelow k (fun i => indicator (i < b)) = min k b := by
  induction k with
  | zero => simp [sumBelow]
  | succ k ih =>
    simp only [sumBelow,ih]
    by_cases h : k < b <;> simp [indicator,h] <;> omega

end Problem16
