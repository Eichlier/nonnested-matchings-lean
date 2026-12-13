import Problem16.CapoyleasPach

namespace Problem16

variable {n : Nat}

/-- Count an array of contributions on the n by n coordinate square. -/
def pairSum (n : Nat) (f : Nat → Nat → Nat) :=
  sumBelow n (fun i => sumBelow n (f i))

theorem pairSum_add (n : Nat) (f g : Nat → Nat → Nat) :
    pairSum n (fun i j => f i j + g i j) = pairSum n f + pairSum n g := by
  unfold pairSum
  simp only [sum_add]

theorem pairSum_congr {f g : Nat → Nat → Nat} (h : ∀ i j, i < n → j < n → f i j = g i j) :
    pairSum n f = pairSum n g := sum_congr (fun i hi => sum_congr (fun j hj => h i j hi hj))

theorem sum_single (k a : Nat) (P : Prop) :
    sumBelow k (fun j => indicator (j = a ∧ P)) = indicator (a < k ∧ P) := by
  classical
  induction k with
  | zero => simp [sumBelow,indicator]
  | succ k ih =>
    simp only [sumBelow,ih]
    by_cases h : P <;> by_cases ha : a < k <;> by_cases eq : k = a <;>
      simp [indicator,h,ha,eq] <;> split <;> omega

noncomputable def longCount (G : OrderedGraph n) :=
  pairSum n (fun i j => indicator (Forward G i j ∧ i+3 ≤ j))

private noncomputable def diagonal (G : OrderedGraph n) (d i j : Nat) :=
  indicator (j = i+d ∧ Forward G i (i+d))

private theorem diagonal_count (G : OrderedGraph n) (d : Nat) :
    pairSum n (diagonal G d) = lengthCount G d := by
  unfold pairSum diagonal lengthCount
  rw [positions_size]
  apply sum_congr
  intro i _
  rw [sum_single]
  apply congrArg indicator
  exact propext ⟨And.right, fun e => ⟨(forward_bounds e).2,e⟩⟩

theorem short_add_long (G : OrderedGraph n) : edgeCount G = shortCount G + longCount G := by
  let L := fun i j => indicator (Forward G i j ∧ i+3 ≤ j)
  have part : edgeCount G = pairSum n (fun i j => (diagonal G 1 i j + diagonal G 2 i j) + L i j) := by
    apply pairSum_congr
    intro i j _ _
    classical
    by_cases e : Forward G i j
    · have lt := (forward_bounds e).1
      by_cases one : j = i+1
      · subst j
        simp [diagonal,L,indicator,e]
      by_cases two : j = i+2
      · subst j
        simp [diagonal,L,indicator,e]
      have far : i+3 ≤ j := by omega
      simp [diagonal,L,indicator,e,one,two,far]
    · have h (d : Nat) : ¬ (j = i+d ∧ Forward G i (i+d)) := fun ⟨eq,ed⟩ => e (eq ▸ ed)
      simp [diagonal,L,indicator,h,e]
  rw [pairSum_add,pairSum_add,diagonal_count,diagonal_count] at part
  exact part

/-- Filling all length-one and length-two edges changes no long edge. -/
def fillShort (G : OrderedGraph n) : OrderedGraph n := fun e => G e ∨ e.IsShort

theorem forward_fill (G : OrderedGraph n) (i j : Nat) :
    Forward (fillShort G) i j ↔ Forward G i j ∨ (i < j ∧ j < n ∧ j ≤ i+2) := by
  constructor
  · rintro ⟨e,(old|short),rfl,rfl⟩
    · exact Or.inl ⟨e,old,rfl,rfl⟩
    · have lt : e.left.val < e.right.val := e.ordered
      unfold Edge.IsShort Edge.length at short
      exact Or.inr ⟨lt,e.right.isLt,by omega⟩
  · rintro (⟨e,old,rfl,rfl⟩ | ⟨lt,hn,small⟩)
    · exact ⟨e,Or.inl old,rfl,rfl⟩
    · let e : Edge n := ⟨⟨i,by omega⟩,⟨j,hn⟩,lt⟩
      exact ⟨e,Or.inr (by change j-i = 1 ∨ j-i = 2; omega),rfl,rfl⟩

theorem fill_preserves_no_M5 (G : OrderedGraph n) (h : ¬ Occurs G .M5) : ¬ Occurs (fillShort G) .M5 := by
  rintro ⟨a,A,b,B,c,C,ea,eb,ec,shape⟩
  obtain ⟨hab,hbc,hcA,hAB,hBC⟩ := shape
  have old {i j} (e : Forward (fillShort G) i j) (far : i+3 ≤ j) : Forward G i j :=
    ((forward_fill G i j).mp e).resolve_right (fun h => by omega)
  exact h ⟨a,A,b,B,c,C,old ea (by omega),old eb (by omega),old ec (by omega),hab,hbc,hcA,hAB,hBC⟩

theorem fill_longCount (G : OrderedGraph n) : longCount (fillShort G) = longCount G := by
  apply pairSum_congr
  intro i j _ _
  apply congrArg indicator
  rw [forward_fill]
  apply propext
  constructor
  · rintro ⟨h,far⟩
    exact ⟨h.resolve_right (fun near => by omega),far⟩
  · exact fun h => ⟨Or.inl h.1,h.2⟩

theorem fill_lengthCount (G : OrderedGraph n) {d : Nat} (hd : d = 1 ∨ d = 2) :
    lengthCount (fillShort G) d = n-d := by
  unfold lengthCount
  rw [positions_size]
  calc
    _ = sumBelow n (fun i => indicator (i < n-d)) := by
      apply sum_congr
      intro i _
      apply congrArg indicator
      rw [forward_fill]
      apply propext
      constructor
      · rintro (e|e)
        · have := (forward_bounds e).2
          omega
        · omega
      · intro hi
        exact Or.inr ⟨by omega,by omega,by omega⟩
    _ = n-d := by rw [sum_threshold]; omega

/-- Ordered-graph form of the upper half of Capoyleas–Pach (k=2). -/
def CapoyleasPach3 : Prop :=
  ∀ {n}, 6 ≤ n → ∀ G : OrderedGraph n, ¬ Occurs G .M5 → edgeCount G + 10 ≤ 4*n

def LongBound3 : Prop :=
  ∀ {n}, 6 ≤ n → ∀ G : OrderedGraph n, ¬ Occurs G .M5 → longCount G + 7 ≤ 2*n

theorem longBound_of_capoyleasPach (cp : CapoyleasPach3) : LongBound3 := by
  intro n hn G h
  have total := cp hn (fillShort G) (fill_preserves_no_M5 G h)
  rw [short_add_long,fill_longCount,shortCount,fill_lengthCount _ (Or.inl rfl),
    fill_lengthCount _ (Or.inr rfl)] at total
  omega

/-- The six-vertex instance of Corollary 2.7 has an independent finite proof.
The three length-three edges themselves form M5, so at least one is missing. -/
theorem six_long_bound (G : OrderedGraph 6) (h : ¬ Occurs G .M5) : longCount G + 7 ≤ 12 := by
  have missing : ∃ a : Nat, a < 3 ∧ ¬ Forward G a (a+3) := by
    by_cases h₀ : Forward G 0 3
    · by_cases h₁ : Forward G 1 4
      · refine ⟨2,by decide,fun h₂ => h ?_⟩
        exact ⟨0,3,1,4,2,5,h₀,h₁,h₂,by simp (config := {decide := true}) [Pattern.shape,increasingSix]⟩
      · exact ⟨1,by decide,h₁⟩
    · exact ⟨0,by decide,h₀⟩
  obtain ⟨a,ha,absent⟩ := missing
  let allowed := fun i j => indicator (i+3 ≤ j ∧ ¬ (i=a ∧ j=a+3))
  have bound : longCount G ≤ pairSum 6 allowed := by
    apply sum_mono
    intro i _
    apply sum_mono
    intro j _
    by_cases edge : Forward G i j ∧ i+3 ≤ j
    · have distinct : ¬ (i=a ∧ j=a+3) := by
        rintro ⟨rfl,rfl⟩
        exact absent edge.1
      have ok : i+3 ≤ j ∧ ¬ (i=a ∧ j=a+3) := ⟨edge.2,distinct⟩
      simp only [allowed,indicator,if_pos edge,if_pos ok,Nat.le_refl]
    · simp [indicator,edge]
  have count : pairSum 6 allowed = 5 := by
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
      simp (config := {decide := true}) [allowed,pairSum,sumBelow,indicator]
  omega

/-- The former external input, now discharged by the original rank-one two-child recursion. -/
theorem capoyleasPach3 : CapoyleasPach3 :=
  fun hn G free => CP.Split.crossing_bound_by_split (by omega) G free

theorem longBound3 : LongBound3 := longBound_of_capoyleasPach capoyleasPach3

end Problem16
