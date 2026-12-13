import Problem16.GlobalCounting

namespace Problem16
namespace CP

/-- Proper crossing of chords in cyclic boundary order, with both chords
stored left to right. All four endpoints have to be distinct. -/
def alternates (a A b B : Nat) : Prop := Crosses a A b B ∨ Crosses b B a A

theorem alternates_iff_opposite_arcs {a A b B : Nat} (ha : a < A) (hb : b < B) :
    alternates a A b B ↔
      (a < b ∧ b < A ∧ (B < a ∨ A < B)) ∨
      (a < B ∧ B < A ∧ (b < a ∨ A < b)) := by
  unfold alternates Crosses
  omega

theorem m5_iff_three_crossings {a A b B c C : Nat} (hab : a < b) (hbc : b < c) :
    Pattern.M5.shape a A b B c C ↔
      alternates a A b B ∧ alternates a A c C ∧ alternates b B c C := by
  simp only [Pattern.shape,increasingSix,alternates,Crosses]
  omega

variable {n : Nat} {G : OrderedGraph n}

/-- Rank one: two chords crossing a fixed present chord cannot cross each
other. The three possible left-endpoint orders are handled before applying M5. -/
theorem crossers_incomparable (free : ¬ Occurs G .M5)
    {a A b B c C : Nat} (ea : Forward G a A) (eb : Forward G b B) (ec : Forward G c C)
    (ab : alternates a A b B) (ac : alternates a A c C) : ¬ alternates b B c C := by
  intro bc
  apply free
  have sym {i I j J} (h : alternates i I j J) : alternates j J i I := Or.symm h
  have make {i I j J k K} (ei : Forward G i I) (ej : Forward G j J) (ek : Forward G k K)
      (ij : i < j) (jk : j < k) (p : alternates i I j J)
      (q : alternates i I k K) (r : alternates j J k K) : Occurs G .M5 :=
    ⟨i,I,j,J,k,K,ei,ej,ek,(m5_iff_three_crossings ij jk).mpr ⟨p,q,r⟩⟩
  have ne {i I j J} (h : alternates i I j J) : i ≠ j := by
    unfold alternates Crosses at h
    omega
  have nab := ne ab
  have nac := ne ac
  have nbc := ne bc
  by_cases h₁ : a < b
  · by_cases h₂ : b < c
    · exact make ea eb ec h₁ h₂ ab ac bc
    · by_cases h₃ : a < c
      · exact make ea ec eb h₃ (by omega) ac ab (sym bc)
      · exact make ec ea eb (by omega) h₁ (sym ac) (sym bc) ab
  · by_cases h₂ : a < c
    · exact make eb ea ec (by omega) h₂ (sym ab) bc ac
    · by_cases h₃ : b < c
      · exact make eb ec ea h₃ (by omega) bc (sym ab) (sym ac)
      · exact make ec eb ea (by omega) (by omega) (sym bc) (sym ac) (sym ab)

/-- Two interior vertices have at most one common neighbor on the complementary
open arc. The two pieces of the outside arc in linear coordinates are both included. -/
theorem exterior_unique (free : ¬ Occurs G .M5) {a b u v x y : Nat} (cut : Forward G a b)
    (au : a < u) (uv : u < v) (vb : v < b)
    (ox : x < a ∨ b < x) (oy : y < a ∨ b < y)
    (cx : Common G u v x) (cy : Common G u v y) : x = y := by
  have ordered {x y : Nat} (xy : x < y) (ox : x < a ∨ b < x) (oy : y < a ∨ b < y)
      (cx : Common G u v x) (cy : Common G u v y) : False := by
    rcases ox with xl | xr <;> rcases oy with yl | yr
    · have e := forward_of_adj_lt (by omega : x < u) (Or.symm cx.1)
      have f := forward_of_adj_lt (by omega : y < v) (Or.symm cy.2)
      apply crossers_incomparable free cut e f <;> unfold alternates Crosses <;> omega
    · have e := forward_of_adj_lt (by omega : x < v) (Or.symm cx.2)
      have f := forward_of_adj_lt (by omega : u < y) cy.1
      apply crossers_incomparable free cut e f <;> unfold alternates Crosses <;> omega
    · omega
    · have e := forward_of_adj_lt (by omega : u < x) cx.1
      have f := forward_of_adj_lt (by omega : v < y) cy.2
      apply crossers_incomparable free cut e f <;> unfold alternates Crosses <;> omega
  by_cases xy : x < y
  · exact False.elim (ordered xy ox oy cx cy)
  by_cases yx : y < x
  · exact False.elim (ordered yx oy ox cy cx)
  omega

/-- Select a present long chord of minimum linear span. -/
theorem minimal_chord (ex : ∃ a b, Forward G a b ∧ a+3 ≤ b) :
    ∃ a b, Forward G a b ∧ a+3 ≤ b ∧
      ∀ i j, Forward G i j → i+3 ≤ j → b-a ≤ j-i := by
  let P := fun d => ∃ a b, Forward G a b ∧ a+3 ≤ b ∧ b-a=d
  have least (d : Nat) : P d → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      by_cases smaller : ∃ k, k < d ∧ P k
      · obtain ⟨k,hk,hp⟩ := smaller
        exact ih k hk hp
      · exact ⟨d,hd,fun k hk => Nat.le_of_not_lt (fun lt => smaller ⟨k,lt,hk⟩)⟩
  obtain ⟨i,j,e,h⟩ := ex
  obtain ⟨m,⟨a,b,ab,far,eq⟩,best⟩ := least (j-i) ⟨i,j,e,h,rfl⟩
  exact ⟨a,b,ab,far,fun x y f dist => eq ▸ best (y-x) ⟨x,y,f,dist,rfl⟩⟩


theorem interior_candidates {a b x : Nat} (far : a+3 ≤ b)
    (best : ∀ i j, Forward G i j → i+3 ≤ j → b-a ≤ j-i)
    (ax : a ≤ x) (xb : x ≤ b) (common : Common G (a+1) (a+2) x) :
    x = a ∨ x = a+3 := by
  have h₁ : x ≠ a+1 := fun eq => adj_self_false G _ (eq ▸ common.1)
  have h₂ : x ≠ a+2 := fun eq => adj_self_false G _ (eq ▸ common.2)
  by_cases large : a+4 ≤ x
  · have e := forward_of_adj_lt (by omega : a+1 < x) common.1
    have bound := best _ _ e large
    omega
  · omega

theorem count_at_most_three {P : Nat → Prop} {i j k : Nat}
    (cover : ∀ x, P x → x=i ∨ x=j ∨ x=k) :
    (positions n P).length ≤ 3 := by
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨x,mem,inc⟩ := ordered_sample (k := 4) many
  have h₀ := cover _ (mem 0)
  have h₁ := cover _ (mem 1)
  have h₂ := cover _ (mem 2)
  have h₃ := cover _ (mem 3)
  have h01 := inc 0 1 (by decide)
  have h12 := inc 1 2 (by decide)
  have h23 := inc 2 3 (by decide)
  omega

theorem light_pair {m : Nat} (G : OrderedGraph (m+1)) (hm : 0 < m)
    (free : ¬ Occurs G .M5) :
    ∃ u : Fin m, commonCount G u (u.val+1) ≤ 3 := by
  by_cases long : ∃ a b, Forward G a b ∧ a+3 ≤ b
  · obtain ⟨a,b,cut,far,best⟩ := minimal_chord long
    have bn := (forward_bounds cut).2
    let u : Fin m := ⟨a+1,by omega⟩
    refine ⟨u,?_⟩
    change (positions (m+1) (Common G (a+1) (a+2))).length ≤ 3
    let Outside := fun x => x < a ∨ b < x
    by_cases has : ∃ z, Outside z ∧ Common G (a+1) (a+2) z
    · obtain ⟨z,out,cz⟩ := has
      apply count_at_most_three (i := a) (j := a+3) (k := z)
      intro x cx
      by_cases ox : Outside x
      · exact Or.inr (Or.inr (exterior_unique free cut (by omega) (by omega) (by omega) ox out cx cz))
      · change ¬ (x < a ∨ b < x) at ox
        exact (interior_candidates far best (by omega) (by omega) cx).elim Or.inl (fun e => Or.inr (Or.inl e))
    · apply count_at_most_three (i := a) (j := a+3) (k := a)
      intro x cx
      have ox : ¬ (x < a ∨ b < x) := fun h => has ⟨x,h,cx⟩
      exact (interior_candidates far best (by omega) (by omega) cx).elim Or.inl (fun e => Or.inr (Or.inl e))
  · refine ⟨⟨0,hm⟩,?_⟩
    apply count_at_most_three (i := 0) (j := 1) (k := 2)
    intro x cx
    change Common G 0 1 x at cx
    by_cases big : 3 ≤ x
    · exact False.elim (long ⟨0,x,forward_of_adj_lt (by omega) cx.1,big⟩)
    · omega

/-- The crossing-only upper bound. Each step contracts one adjacent pair,
losing at most three duplicated incidences and its one possible internal edge. -/
theorem crossing_bound {n : Nat} (hn : 5 ≤ n) (G : OrderedGraph n) (free : ¬ Occurs G .M5) :
    edgeCount G + 10 ≤ 4*n := by
  have bound (d : Nat) : ∀ H : OrderedGraph (5+d), ¬ Occurs H .M5 → edgeCount H + 10 ≤ 4*(5+d) := by
    induction d with
    | zero =>
      intro H _
      have h := five_vertex_bound H
      omega
    | succ d ih =>
      intro H h
      obtain ⟨u,light⟩ := light_pair (m := 5+d) H (by omega) h
      let K := mergeAdjacent H u
      have smaller := ih K (fun occurs => h (pattern_lifts .M5 u occurs))
      have exactCount := merge_edge_count H u
      have internal : indicator (Adj H u (u.val+1)) ≤ 1 := by
        classical
        unfold indicator
        split <;> decide
      change edgeCount H = edgeCount K + _ + _ at exactCount
      omega
  obtain ⟨d,rfl⟩ : ∃ d, n=5+d := ⟨n-5,by omega⟩
  exact bound d G free


/-- Signed vertical distance from (t,t²) to the line through (a,a²),(b,b²).
The line has equation y=(a+b)x-ab. -/
def lineGap (a b t : Nat) : Int :=
  (t:Int)*t - (((a:Int)+b)*t - (a:Int)*b)

theorem lineGap_factor (a b t : Nat) :
    lineGap a b t = ((t:Int)-a)*((t:Int)-b) := by
  simp only [lineGap, Int.sub_mul,Int.mul_sub,Int.add_mul]
  rw [Int.mul_comm (t:Int) (b:Int)]
  omega

theorem lineGap_sign {a b : Nat} (ab : a < b) (t : Nat) :
    (lineGap a b t < 0 ↔ a < t ∧ t < b) ∧ (0 < lineGap a b t ↔ t < a ∨ b < t) := by
  rw [lineGap_factor]
  by_cases lo : t < a
  · have pos := Int.mul_pos_of_neg_of_neg (Int.sub_neg_of_lt (show (t:Int) < a by omega))
      (Int.sub_neg_of_lt (show (t:Int) < b by omega))
    omega
  by_cases hi : b < t
  · have pos := Int.mul_pos (show 0 < (t:Int)-a by omega) (show 0 < (t:Int)-b by omega)
    omega
  by_cases eq₁ : t=a
  · subst t
    simp [ab,Nat.not_lt_of_ge (Nat.le_of_lt ab)]
  by_cases eq₂ : t=b
  · subst t
    simp [ab,Nat.not_lt_of_ge (Nat.le_of_lt ab)]
  have neg := Int.mul_neg_of_pos_of_neg (show 0 < (t:Int)-a by omega) (show (t:Int)-b < 0 by omega)
  omega

/-- Standard strict two-sided line test for a proper intersection of two segments. -/
def straddles (a A b B : Nat) : Prop :=
  (lineGap a A b < 0 ∧ 0 < lineGap a A B) ∨ (0 < lineGap a A b ∧ lineGap a A B < 0)

theorem parabola_crossing_iff {a A b B : Nat} (ha : a < A) (hb : b < B) :
    (straddles a A b B ∧ straddles b B a A) ↔ alternates a A b B := by
  simp only [straddles,(lineGap_sign ha _).1,(lineGap_sign ha _).2,
    (lineGap_sign hb _).1,(lineGap_sign hb _).2, alternates, Crosses]
  omega


/-- In the two clockwise arc orders, comparability in the CP partial order
is strict increase of both coordinates. Under no M5 there is only one layer. -/
theorem cut_grid_antichain {a b : Nat} (cut : Forward G a b) (free : ¬ Occurs G .M5)
    {p p' q q' : Nat} (ap : a < p) (pp : p < p') (pb : p' < b)
    (bq : b < q) (qq : q < q') (e : Forward G p q) (f : Forward G p' q') : False := by
  apply crossers_incomparable free cut e f <;> unfold alternates Crosses <;> omega

/-- Claim 4 for the nonempty rank-one layer. Rows and columns are counted
only if incident with an edge. Adding a row reuses at most one old column. -/
theorem rank_layer_count (R : Nat → Nat → Prop) (rows cols : Nat)
    (anti : ∀ i i' j j', i < i' → j < j' → R i j → R i' j' → False) :
    let activeRow := fun i => ∃ j, j < cols ∧ R i j
    let activeCol := fun k j => ∃ i, i < k ∧ R i j
    sumBelow rows (fun i => sumBelow cols (fun j => indicator (R i j))) +
      indicator (∃ i, i < rows ∧ activeRow i) ≤
      sumBelow rows (fun i => indicator (activeRow i)) +
      sumBelow cols (fun j => indicator (activeCol rows j)) := by
  classical
  intro row col
  let used := fun k => ∃ i, i < k ∧ row i
  induction rows with
  | zero =>
    simp [sumBelow,indicator]
  | succ k ih =>
    let old := fun j => col k j
    let newRow := fun j => R k j
    let shared := sumBelow cols (fun j => indicator (old j ∧ newRow j))
    have colEq (j : Nat) : col (k+1) j ↔ old j ∨ newRow j := by
      constructor
      · rintro ⟨i,hi,e⟩
        by_cases last : i=k
        · subst i; exact Or.inr e
        · exact Or.inl ⟨i,by omega,e⟩
      · rintro (⟨i,hi,e⟩ | e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨k,by omega,e⟩
    have balance := sum_congr (k := cols) (f := fun j => indicator (old j) + indicator (newRow j))
      (g := fun j => indicator (col (k+1) j) + indicator (old j ∧ newRow j)) (by
        intro j _
        dsimp only
        rw [propext (colEq j)]
        by_cases h : old j <;> by_cases g : newRow j <;> simp [indicator,h,g])
    rw [sum_add,sum_add] at balance
    have sharedSmall : shared ≤ 1 := by
      change sumBelow cols _ ≤ 1
      rw [← positions_size]
      apply Nat.le_of_not_lt
      intro many
      obtain ⟨x,hx,inc⟩ := ordered_sample (k := 2) many
      obtain ⟨i,hi,edge⟩ := (hx 0).1
      exact anti i k (x 0) (x 1) hi (inc 0 1 (by decide)) edge (hx 1).2
    have usedEq : used (k+1) ↔ used k ∨ row k := by
      constructor
      · rintro ⟨i,hi,e⟩
        by_cases last : i=k
        · exact Or.inr (last ▸ e)
        · exact Or.inl ⟨i,by omega,e⟩
      · rintro (⟨i,hi,e⟩ | e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨k,by omega,e⟩
    have empty (disj : ¬ used k ∨ ¬ row k) : shared = 0 := by
      change sumBelow cols _ = 0
      rw [← sum_zero cols]
      apply sum_congr
      intro j hj
      have hn : ¬ (old j ∧ newRow j) := by
        rintro ⟨⟨i,hi,e⟩,f⟩
        exact disj.elim (fun h => h ⟨i,hi,j,hj,e⟩) (fun h => h ⟨j,hj,f⟩)
      simp [indicator,hn]
    have extra : shared + indicator (used (k+1)) ≤ indicator (used k) + indicator (row k) := by
      rw [propext usedEq]
      by_cases h : used k
      · by_cases g : row k
        · simp [indicator,h,g]; omega
        · simp [indicator,h,g,empty (Or.inr g)]
      · by_cases g : row k <;> simp [indicator,h,g,empty (Or.inl h)]
    change sumBelow k _ + indicator (used k) ≤ _ at ih
    change sumBelow k _ + sumBelow cols (fun j => indicator (newRow j)) + indicator (used (k+1)) ≤
      sumBelow k _ + indicator (row k) + sumBelow cols (fun j => indicator (col (k+1) j))
    change sumBelow cols (fun j => indicator (col k j)) + _ = _ + shared at balance
    omega


/-! The original two-child split at a chord, labelled 0,b clockwise.
The two open arcs have p and q vertices. The following count is independent
of the single-contraction specialization used in crossing_bound. -/
namespace Split

inductive Vertex where
  | a | p (i : Nat) | b | q (j : Nat)
  deriving DecidableEq

def label (p t : Nat) : Vertex :=
  if t=0 then .a else if t ≤ p then .p (t-1) else if t=p+1 then .b else .q (t-(p+2))

structure Diagram where
  cut : Prop
  ap : Nat → Prop
  pb : Nat → Prop
  aq : Nat → Prop
  bq : Nat → Prop
  pp : Nat → Nat → Prop
  qq : Nat → Nat → Prop
  pq : Nat → Nat → Prop

def Diagram.rel (D : Diagram) : Vertex → Vertex → Prop
  | .a, .b => D.cut
  | .a, .p i => D.ap i
  | .p i, .b => D.pb i
  | .a, .q j => D.aq j
  | .b, .q j => D.bq j
  | .p i, .p j => i<j ∧ D.pp i j
  | .q i, .q j => i<j ∧ D.qq i j
  | .p i, .q j => D.pq i j
  | _, _ => False

def Diagram.graph (D : Diagram) (p q : Nat) : OrderedGraph (p+2+q) :=
  fun e => D.rel (label p e.left.val) (label p e.right.val)

private theorem label_a (p : Nat) : label p 0 = .a := by simp [label]
private theorem label_p {p i : Nat} (h : i < p) : label p (i+1) = .p i := by
  simp [label, show i+1 ≤ p by omega]
private theorem label_b (p : Nat) : label p (p+1) = .b := by simp [label]
private theorem label_q (p j : Nat) : label p (p+2+j) = .q j := by
  simp [label,show p+2+j ≠ 0 by omega,show ¬ p+2+j ≤ p by omega,show p+2+j ≠ p+1 by omega]; omega

private theorem coordinate_cases (p t : Nat) : t=0 ∨ (∃ i, i<p ∧ t=i+1) ∨ t=p+1 ∨ ∃ j, t=p+2+j := by
  by_cases z : t=0
  · exact Or.inl z
  by_cases small : t≤p
  · exact Or.inr (Or.inl ⟨t-1,by omega,by omega⟩)
  by_cases stop : t=p+1
  · exact Or.inr (Or.inr (Or.inl stop))
  · exact Or.inr (Or.inr (Or.inr ⟨t-(p+2),by omega⟩))

theorem rel_ordered (D : Diagram) {p i j : Nat} (h : D.rel (label p i) (label p j)) : i < j := by
  rcases coordinate_cases p i with rfl | ⟨i,hi,rfl⟩ | rfl | ⟨i,rfl⟩ <;>
    rcases coordinate_cases p j with rfl | ⟨j,hj,rfl⟩ | rfl | ⟨j,rfl⟩ <;>
    simp_all only [label_a,label_p,label_b,label_q,Diagram.rel] <;> omega

theorem forward_diagram (D : Diagram) {p q i j : Nat} (hj : j < p+2+q) :
    Forward (D.graph p q) i j ↔ D.rel (label p i) (label p j) := by
  constructor
  · rintro ⟨e,he,rfl,rfl⟩
    exact he
  · intro he
    have hij := rel_ordered D he
    exact ⟨⟨⟨i,by omega⟩,⟨j,hj⟩,hij⟩,he,rfl,rfl⟩

private theorem sum_interval (k m : Nat) (f : Nat → Nat) :
    sumBelow (k+m) f = sumBelow k f + sumBelow m (fun j => f (k+j)) := by
  induction m with
  | zero => simp [sumBelow]
  | succ m ih => change sumBelow (k+m) f + _ = _; rw [ih]; simp [sumBelow,Nat.add_assoc]

private theorem sum_blocks (p q : Nat) (f : Vertex → Nat) :
    sumBelow (p+2+q) (fun i => f (label p i)) =
    f .a + sumBelow p (fun i => f (.p i)) + f .b + sumBelow q (fun j => f (.q j)) := by
  rw [sum_interval (p+2) q]
  change (sumBelow (p+1) _ + _) + _ = _
  rw [Nat.add_comm p 1, sum_interval 1 p]
  have mid := sum_congr (k := p) (f := fun i => f (label p (1+i))) (g := fun i => f (.p i))
    (fun i hi => by dsimp only; rw [Nat.add_comm 1 i,label_p hi])
  simp only [mid,sumBelow,label_a,label_q,Nat.zero_add]
  rw [show 1+p=p+1 by omega,label_b]

private noncomputable def weight (n : Nat) (P : Nat → Prop) := sumBelow n (fun i => indicator (P i))
private noncomputable def rect (p q : Nat) (R : Nat → Nat → Prop) :=
  sumBelow p (fun i => weight q (R i))

private noncomputable def leftSize (D : Diagram) (p : Nat) :=
  weight p D.ap + weight p D.pb + rect p p (fun i j => i<j ∧ D.pp i j)

private noncomputable def rightSize (D : Diagram) (q : Nat) :=
  weight q D.aq + weight q D.bq + rect q q (fun i j => i<j ∧ D.qq i j)

theorem count_diagram (D : Diagram) (p q : Nat) :
    edgeCount (D.graph p q) = indicator D.cut + leftSize D p + rightSize D q + rect p q D.pq := by
  let row := fun s => sumBelow (p+2+q) (fun j => indicator (D.rel s (label p j)))
  have original : edgeCount (D.graph p q) = sumBelow (p+2+q) (fun i => row (label p i)) := by
    apply sum_congr
    intro i _
    apply sum_congr
    intro j hj
    exact congrArg indicator (propext (forward_diagram D hj))
  rw [original,sum_blocks]
  have expand (s : Vertex) : row s = _ := sum_blocks p q (fun t => indicator (D.rel s t))
  have zeroBit : indicator False = 0 := by simp [indicator]
  simp only [expand]
  simp only [Diagram.rel, zeroBit, sum_zero, Nat.zero_add, Nat.add_zero, sum_add]
  unfold leftSize rightSize rect weight
  dsimp only
  omega


def activeRow (D : Diagram) (q i : Nat) := ∃ j, j<q ∧ D.pq i j
def activeCol (D : Diagram) (p j : Nat) := ∃ i, i<p ∧ D.pq i j

/-- The marker represents the opposite arc. Its two boundary edges are filled. -/
def leftChild (D : Diagram) (q : Nat) : Diagram :=
  { D with aq := fun _ => True, bq := fun _ => True, qq := fun _ _ => False,
           pq := fun i _ => activeRow D q i }

def rightChild (D : Diagram) (p : Nat) : Diagram :=
  { D with ap := fun _ => True, pb := fun _ => True, pp := fun _ _ => False,
           pq := fun _ j => activeCol D p j }

private theorem left_count (D : Diagram) (p q : Nat) :
    edgeCount ((leftChild D q).graph p 1) =
      indicator D.cut + leftSize D p + weight p (activeRow D q) + 2 := by
  rw [count_diagram]
  change indicator D.cut + leftSize D p + rightSize (leftChild D q) 1 + _ = _
  simp [rightSize,rect,weight,leftChild,sumBelow,indicator,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

private theorem right_count (D : Diagram) (p q : Nat) :
    edgeCount ((rightChild D p).graph 1 q) =
      indicator D.cut + rightSize D q + weight q (activeCol D p) + 2 := by
  rw [count_diagram]
  change indicator D.cut + leftSize (rightChild D p) 1 + rightSize D q + _ = _
  simp [leftSize,rect,weight,rightChild,sumBelow,indicator,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

theorem incidence_antichain (D : Diagram) {p q : Nat} (ab : D.cut)
    (free : ¬ Occurs (D.graph p q) .M5) {i i' j j' : Nat}
    (hi : i<i') (hip : i'<p) (hj : j<j') (hjq : j'<q)
    (e : D.pq i j) (f : D.pq i' j') : False := by
  have sep : Forward (D.graph p q) 0 (p+1) := (forward_diagram D (by omega)).mpr
    (by simpa only [label_a,label_b,Diagram.rel] using ab)
  have crossEdge {u v : Nat} (hu : u<p) (hv : v<q) (uv : D.pq u v) :
      Forward (D.graph p q) (u+1) (p+2+v) := (forward_diagram D (by omega)).mpr
        (by simpa only [label_p hu,label_q,Diagram.rel] using uv)
  exact cut_grid_antichain sep free (by omega) (by omega) (by omega) (by omega) (by omega)
    (crossEdge (by omega) (by omega) e) (crossEdge hip hjq f)

theorem two_child_count (D : Diagram) (p q : Nat) (cut : D.cut)
    (nonempty : ∃ i, i<p ∧ activeRow D q i) (free : ¬ Occurs (D.graph p q) .M5) :
    edgeCount (D.graph p q) + 6 ≤ edgeCount ((leftChild D q).graph p 1) +
      edgeCount ((rightChild D p).graph 1 q) := by
  let R := fun i j => i<p ∧ j<q ∧ D.pq i j
  have anti {i i' j j'} (hi : i<i') (hj : j<j') (e : R i j) (f : R i' j') : False :=
    incidence_antichain D cut free hi f.1 hj f.2.1 e.2.2 f.2.2
  have layer := rank_layer_count R p q (fun _ _ _ _ => anti)
  dsimp only at layer
  have cells : rect p q D.pq = sumBelow p (fun i => sumBelow q (fun j => indicator (R i j))) := by
    apply sum_congr
    intro i hi
    apply sum_congr
    intro j hj
    simp [R,hi,hj]
  have rows : weight p (activeRow D q) = sumBelow p (fun i => indicator (∃ j, j<q ∧ R i j)) := by
    apply sum_congr
    intro i hi
    simp [activeRow,R,hi,and_assoc]
  have cols : weight q (activeCol D p) = sumBelow q (fun j => indicator (∃ i, i<p ∧ R i j)) := by
    apply sum_congr
    intro j hj
    simp [activeCol,R,hj,and_assoc]
  obtain ⟨i,hi,j,hj,edge⟩ := nonempty
  have used : ∃ i, i<p ∧ ∃ j, j<q ∧ R i j := ⟨i,hi,j,hj,hi,hj,edge⟩
  rw [← cells,← rows,← cols] at layer
  simp only [indicator,if_pos used] at layer
  rw [count_diagram,left_count,right_count]
  simp only [indicator,if_pos cut]
  omega


/-- Edges in an M5 leave two other endpoints on each open boundary arc.
Hence boundary edges inserted at the markers cannot be used. -/
private theorem lift_deep {m n : Nat} {H : OrderedGraph m} {G : OrderedGraph n}
    (f : Nat → Nat) (reflects : ∀ i j, f i < f j → i < j)
    (pre : ∀ i j, Forward H i j → i+3 ≤ j → j+3 ≤ m+i →
      ∃ x y, Forward G x y ∧ f x=i ∧ f y=j)
    (occ : Occurs H .M5) : Occurs G .M5 := by
  obtain ⟨a,A,b,B,c,C,e,g,h,hab,hbc,hcA,hAB,hBC⟩ := occ
  have last := (forward_bounds h).2
  obtain ⟨x,X,ex,rfl,rfl⟩ := pre a A e (by omega) (by omega)
  obtain ⟨y,Y,ey,rfl,rfl⟩ := pre b B g (by omega) (by omega)
  obtain ⟨z,Z,ez,rfl,rfl⟩ := pre c C h (by omega) (by omega)
  exact ⟨x,X,y,Y,z,Z,ex,ey,ez,reflects _ _ hab,reflects _ _ hbc,reflects _ _ hcA,
    reflects _ _ hAB,reflects _ _ hBC⟩

theorem left_lifts (D : Diagram) (p q : Nat) (occ : Occurs ((leftChild D q).graph p 1) .M5) :
    Occurs (D.graph p q) .M5 := by
  apply lift_deep (fun i => min i (p+2)) (fun i j h => by change min i (p+2) < min j (p+2) at h; omega) _ occ
  intro i j e inner outer
  dsimp only
  have ⟨ij,jn⟩ := forward_bounds e
  have he := (forward_diagram _ jn).mp e
  by_cases core : j ≤ p+1
  · refine ⟨i,j,(forward_diagram D (by omega)).mpr ?_,by omega,by omega⟩
    rcases coordinate_cases p i with rfl | ⟨i,hi,rfl⟩ | rfl | ⟨i,rfl⟩ <;>
      rcases coordinate_cases p j with rfl | ⟨j,hj,rfl⟩ | rfl | ⟨j,rfl⟩ <;>
      first | omega | (simp_all only [label_a,label_p,label_b,label_q,Diagram.rel,leftChild,and_self])
  · have last : j=p+2+0 := by omega
    subst j
    have interior : 0<i ∧ i≤p := by omega
    obtain ⟨s,hs,rfl⟩ : ∃ s, s<p ∧ i=s+1 := ⟨i-1,by omega,by omega⟩
    simp only [label_p hs,label_q,Diagram.rel,leftChild] at he
    obtain ⟨t,ht,st⟩ := he
    exact ⟨s+1,p+2+t,(forward_diagram D (by omega)).mpr
      (by simpa only [label_p hs,label_q,Diagram.rel] using st),by omega,by omega⟩

private def projectP (p i : Nat) := if i=0 then 0 else if i≤p then 1 else i-p+1

theorem right_lifts (D : Diagram) (p q : Nat) (occ : Occurs ((rightChild D p).graph 1 q) .M5) :
    Occurs (D.graph p q) .M5 := by
  have refl (i j : Nat) (lt : projectP p i < projectP p j) : i < j := by
    unfold projectP at lt
    split at lt <;> (repeat' split at lt) <;> omega
  apply lift_deep (projectP p) refl _ occ
  intro i j e inner outer
  have ⟨ij,jn⟩ := forward_bounds e
  have he := (forward_diagram _ jn).mp e
  -- A deep edge ends on the retained Q arc. Its left end is a, the marker, b, or another Q vertex.
  obtain ⟨t,ht,rfl⟩ : ∃ t, t<q ∧ j=1+2+t := ⟨j-3,by omega,by omega⟩
  have projQ (s : Nat) : projectP p (p+2+s) = 1+2+s := by
    simp [projectP,show p+2+s≠0 by omega,show ¬ p+2+s≤p by omega]; omega
  rcases coordinate_cases 1 i with rfl | ⟨s,hs,rfl⟩ | rfl | ⟨s,rfl⟩
  · refine ⟨0,p+2+t,(forward_diagram D (by omega)).mpr ?_,by simp [projectP],projQ t⟩
    simpa only [label_a,label_q,Diagram.rel,rightChild] using he
  · have sz : s=0 := by omega
    subst s
    simp only [label_p (show 0<1 by decide),label_q,Diagram.rel,rightChild] at he
    obtain ⟨s,hs,st⟩ := he
    exact ⟨s+1,p+2+t,(forward_diagram D (by omega)).mpr
      (by simpa only [label_p hs,label_q,Diagram.rel] using st),by simp [projectP,show s+1≤p by omega],projQ t⟩
  · refine ⟨p+1,p+2+t,(forward_diagram D (by omega)).mpr ?_,by simp [projectP,show ¬ p+1≤p by omega]; omega,projQ t⟩
    simpa only [label_b,label_q,Diagram.rel,rightChild] using he
  · refine ⟨p+2+s,p+2+t,(forward_diagram D (by omega)).mpr ?_,projQ s,projQ t⟩
    simpa only [label_q,Diagram.rel,rightChild] using he

/-- CP's two smaller polygons (with the two harmless boundary edges already
inserted on each side) give exactly the slack needed by the induction. -/
theorem two_child_step (D : Diagram) (p q : Nat) (hp : 2≤p) (hq : 2≤q)
    (ab : D.cut) (crossed : ∃ i, i<p ∧ activeRow D q i) (free : ¬ Occurs (D.graph p q) .M5)
    (ih : ∀ m, 5≤m → m<p+2+q → ∀ G : OrderedGraph m, ¬ Occurs G .M5 → edgeCount G + 10 ≤ 4*m) :
    edgeCount (D.graph p q) + 10 ≤ 4*(p+2+q) := by
  have balance := two_child_count D p q ab crossed free
  have l := ih (p+2+1) (by omega) (by omega) ((leftChild D q).graph p 1)
    (fun occ => free (left_lifts D p q occ))
  have r := ih (1+2+q) (by omega) (by omega) ((rightChild D p).graph 1 q)
    (fun occ => free (right_lifts D p q occ))
  omega


/-- Put an ordinary ordered graph in the four-part coordinates with a=0. -/
def ofGraph {p q : Nat} (G : OrderedGraph (p+2+q)) : Diagram where
  cut := Forward G 0 (p+1)
  ap i := Forward G 0 (i+1)
  pb i := Forward G (i+1) (p+1)
  aq j := Forward G 0 (p+2+j)
  bq j := Forward G (p+1) (p+2+j)
  pp i j := Forward G (i+1) (j+1)
  qq i j := Forward G (p+2+i) (p+2+j)
  pq i j := Forward G (i+1) (p+2+j)

theorem graph_roundtrip (p q : Nat) (G : OrderedGraph (p+2+q)) : (ofGraph G).graph p q = G := by
  funext e
  apply propext
  rw [← forward_iff_edge G e]
  change (ofGraph G).rel (label p e.left.val) (label p e.right.val) ↔ _
  generalize hi : e.left.val = i
  generalize hj : e.right.val = j
  have ord : i<j := hi ▸ hj ▸ e.ordered
  rcases coordinate_cases p i with rfl | ⟨i,hi',rfl⟩ | rfl | ⟨i,rfl⟩ <;>
    rcases coordinate_cases p j with rfl | ⟨j,hj',rfl⟩ | rfl | ⟨j,rfl⟩ <;>
    first | omega | (simp_all only [label_a,label_p,label_b,label_q,Diagram.rel,ofGraph]; try omega)
  all_goals exact ⟨And.right,fun h => ⟨by omega,h⟩⟩

private def padWrap {n : Nat} (G : OrderedGraph n) : OrderedGraph n :=
  fun e => G e ∨ (e.left.val=1 ∧ e.right.val+1=n)

private theorem wrap_mono {n : Nat} (G : OrderedGraph n) : edgeCount G ≤ edgeCount (padWrap G) := by
  apply sum_mono
  intro i _
  apply sum_mono
  intro j _
  by_cases edge : Forward G i j
  · obtain ⟨e,he,hi,hj⟩ := edge
    have pad : Forward (padWrap G) i j := ⟨e,Or.inl he,hi,hj⟩
    simp [indicator,pad,show Forward G i j from ⟨e,he,hi,hj⟩]
  · simp [indicator,edge]

private theorem wrap_safe {n : Nat} (G : OrderedGraph n) (free : ¬ Occurs G .M5) :
    ¬ Occurs (padWrap G) .M5 := by
  intro occ
  apply free
  apply lift_deep id (fun _ _ h => h) _ occ
  intro i j edge _ outer
  obtain ⟨e,h,rfl,rfl⟩ := edge
  have old := h.resolve_right (fun eq => by omega)
  exact ⟨_,_,⟨e,old,rfl,rfl⟩,rfl,rfl⟩

/-- Any cut incident with vertex zero and with two points on each open arc
fits the original recursion after adding the harmless chord (1,n-1). -/
theorem rooted_cut_step (p q : Nat) (hp : 2≤p) (hq : 2≤q) (G : OrderedGraph (p+2+q))
    (cut : Forward G 0 (p+1)) (free : ¬ Occurs G .M5)
    (ih : ∀ m, 5≤m → m<p+2+q → ∀ H : OrderedGraph m, ¬ Occurs H .M5 → edgeCount H + 10 ≤ 4*m) :
    edgeCount G + 10 ≤ 4*(p+2+q) := by
  let H := padWrap G
  let D := ofGraph H
  have round : D.graph p q = H := graph_roundtrip p q H
  have ab : D.cut := by
    obtain ⟨e,he,hl,hr⟩ := cut
    exact ⟨e,Or.inl he,hl,hr⟩
  have cross : ∃ i, i<p ∧ activeRow D q i := by
    refine ⟨0,by omega,q-1,by omega,?_⟩
    let t := p+2+(q-1)
    have last : t+1=p+2+q := by dsimp [t]; omega
    exact ⟨⟨⟨1,by omega⟩,⟨t,by omega⟩,by change 1<t; omega⟩,Or.inr ⟨rfl,last⟩,rfl,rfl⟩
  have rec := two_child_step D p q hp hq ab cross (round ▸ wrap_safe G free) ih
  rw [round] at rec
  have mono : edgeCount G ≤ edgeCount H := wrap_mono G
  omega


/-- If the root has no diagonal deep on both sides, its neighbors are among
the two nearest vertices in each cyclic direction. Contract the first pair. -/
private theorem root_without_cut {m : Nat} (hm : 5≤m) (G : OrderedGraph (m+1))
    (none : ¬ ∃ b, 3≤b ∧ b+3≤m+1 ∧ Forward G 0 b) :
    ∃ u : Fin m, edgeCount G ≤ edgeCount (mergeAdjacent G u)+4 := by
  let u : Fin m := ⟨0,by omega⟩
  have common : commonCount G u (u.val+1) ≤ 3 := by
    apply count_at_most_three (i := 2) (j := m-1) (k := m)
    intro x cx
    change Common G 0 1 x at cx
    have pos : 0<x := by
      by_cases zero : x=0
      · exact False.elim (adj_self_false G 0 (zero ▸ cx.1))
      · omega
    have notOne : x≠1 := fun eq => adj_self_false G 1 (eq ▸ cx.2)
    have e := forward_of_adj_lt pos cx.1
    have bound := (forward_bounds e).2
    have noDeep : ¬ (3≤x ∧ x+3≤m+1) := fun t => none ⟨x,t.1,t.2,e⟩
    omega
  have internal : indicator (Adj G u (u.val+1)) ≤ 1 := by
    classical
    unfold indicator
    split <;> decide
  have eq := merge_edge_count G u
  exact ⟨u,by omega⟩

/-- Original two-child CP recursion, specialized to the one nonempty rank.
A fixed root suffices: when it has no suitable cut its contraction costs at most four. -/
theorem crossing_bound_by_split {n : Nat} (hn : 5≤n) (G : OrderedGraph n)
    (free : ¬ Occurs G .M5) : edgeCount G + 10 ≤ 4*n := by
  have bound (k : Nat) : 5≤k → ∀ H : OrderedGraph k, ¬ Occurs H .M5 → edgeCount H+10≤4*k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro size H ok
      by_cases base : k=5
      · subst k
        have h := five_vertex_bound H
        omega
      by_cases cut : ∃ b, 3≤b ∧ b+3≤k ∧ Forward H 0 b
      · obtain ⟨b,lo,hi,edge⟩ := cut
        obtain ⟨p,rfl⟩ : ∃ p, b=p+1 := ⟨b-1,by omega⟩
        obtain ⟨q,rfl⟩ : ∃ q, k=p+2+q := ⟨k-(p+2),by omega⟩
        exact rooted_cut_step p q (by omega) (by omega) H edge ok (fun m hm lt => ih m lt hm)
      · cases k with
        | zero => omega
        | succ m =>
          obtain ⟨u,loss⟩ := root_without_cut (by omega) H cut
          have smaller := ih m (by omega) (by omega) (mergeAdjacent H u)
            (fun occurs => ok (pattern_lifts .M5 u occurs))
          omega
  exact bound n hn G free

end Split

end CP
end Problem16
