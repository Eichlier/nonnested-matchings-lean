import Problem16.Definitions

namespace Problem16

/-- Arguments are the endpoints of three edges, written (a,A), (b,B), (c,C). -/
abbrev Shape := Nat → Nat → Nat → Nat → Nat → Nat → Prop

def Separated (a A b B : Nat) : Prop := a < A ∧ A < b ∧ b < B
def Crosses (a A b B : Nat) : Prop := a < b ∧ b < A ∧ A < B
def Nests (a A b B : Nat) : Prop := a < b ∧ b < B ∧ B < A

def Independent (a A b B : Nat) : Prop :=
  Separated a A b B ∨ Crosses a A b B ∨ Nests a A b B

/-- Sorting the three edges by left endpoint gives one spelling of each matching. -/
def Matching3 : Shape := fun a A b B c C =>
  Independent a A b B ∧ Independent a A c C ∧ Independent b B c C

def WeakShape : Shape := fun a A b B c C =>
  Matching3 a A b B c C ∧ ¬ Nests a A b B ∧ ¬ Nests a A c C ∧ ¬ Nests b B c C

/-- Equal labels put edges in one crossing block. Distinct blocks are separated by weak nonnesting. -/
def StrongShape : Shape := fun a A b B c C =>
  WeakShape a A b B c C ∧ ∃ x y z : Nat,
    (Crosses a A b B ↔ x = y) ∧ (Crosses a A c C ↔ x = z) ∧ (Crosses b B c C ↔ y = z)

inductive Pattern where
  | M1 | M2 | M3 | M4 | M5
  deriving DecidableEq, Repr

def increasingSix (s t u v w x : Nat) : Prop := s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < x

def Pattern.shape : Pattern → Shape
  | .M1 => fun a A b B c C => increasingSix a A b B c C
  | .M2 => fun a A b B c C => increasingSix a A b c B C
  | .M3 => fun a A b B c C => increasingSix a b A B c C
  | .M4 => fun a A b B c C => increasingSix a b A c B C
  | .M5 => fun a A b B c C => increasingSix a b c A B C

variable {n : Nat}

/-- Non-induced occurrence: only the three selected graph edges must exist. -/
def Realizes (G : OrderedGraph n) (S : Shape) : Prop :=
  ∃ a A b B c C, Forward G a A ∧ Forward G b B ∧ Forward G c C ∧ S a A b B c C

def Occurs (G : OrderedGraph n) (p : Pattern) : Prop := Realizes G p.shape
def AvoidWeak (G : OrderedGraph n) : Prop := ¬ Realizes G WeakShape
def AvoidStrong (G : OrderedGraph n) : Prop := ¬ Realizes G StrongShape

theorem independent_nonnested (a A b B : Nat) :
    Independent a A b B ∧ ¬ Nests a A b B ↔ Separated a A b B ∨ Crosses a A b B := by
  unfold Independent Separated Crosses Nests
  omega

theorem weakShape_iff_patterns (a A b B c C : Nat) :
    WeakShape a A b B c C ↔
      Pattern.M1.shape a A b B c C ∨ Pattern.M2.shape a A b B c C ∨
      Pattern.M3.shape a A b B c C ∨ Pattern.M4.shape a A b B c C ∨
      Pattern.M5.shape a A b B c C := by
  constructor
  · rintro ⟨⟨ab, ac, bc⟩, nab, nac, nbc⟩
    have h₁ := (independent_nonnested ..).mp ⟨ab, nab⟩
    have h₂ := (independent_nonnested ..).mp ⟨ac, nac⟩
    have h₃ := (independent_nonnested ..).mp ⟨bc, nbc⟩
    clear ab ac bc nab nac nbc
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
      simp only [Pattern.shape, increasingSix, Separated, Crosses] at * <;> omega
  · intro h
    rcases h with h | h | h | h | h <;>
      simp only [Pattern.shape, increasingSix, WeakShape, Matching3, Independent,
        Separated, Crosses, Nests] at * <;> omega

theorem strongShape_iff_patterns (a A b B c C : Nat) :
    StrongShape a A b B c C ↔
      Pattern.M1.shape a A b B c C ∨ Pattern.M2.shape a A b B c C ∨
      Pattern.M3.shape a A b B c C ∨ Pattern.M5.shape a A b B c C := by
  constructor
  · rintro ⟨hw, x, y, z, hxy, hxz, hyz⟩
    rcases (weakShape_iff_patterns ..).mp hw with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · simp only [Crosses, Pattern.shape, increasingSix] at h hxy hxz hyz
      omega
    · exact Or.inr (Or.inr (Or.inr h))
  · intro h
    refine ⟨(weakShape_iff_patterns ..).mpr (by rcases h with h | h | h | h <;> simp [h]), ?_⟩
    rcases h with h | h | h | h
    · exact ⟨0, 1, 2, by simp [Pattern.shape, increasingSix, Crosses] at * <;> omega⟩
    · exact ⟨0, 1, 1, by simp [Pattern.shape, increasingSix, Crosses] at * <;> omega⟩
    · exact ⟨0, 0, 1, by simp [Pattern.shape, increasingSix, Crosses] at * <;> omega⟩
    · exact ⟨0, 0, 0, by simp [Pattern.shape, increasingSix, Crosses] at * <;> omega⟩

theorem avoidStrong_iff {G : OrderedGraph n} :
    AvoidStrong G ↔ ¬ Occurs G .M1 ∧ ¬ Occurs G .M2 ∧ ¬ Occurs G .M3 ∧ ¬ Occurs G .M5 := by
  simp only [AvoidStrong, Occurs, Realizes, strongShape_iff_patterns]
  simp only [and_or_left, exists_or, not_or]

theorem avoidWeak_iff {G : OrderedGraph n} :
    AvoidWeak G ↔ ¬ Occurs G .M1 ∧ ¬ Occurs G .M2 ∧ ¬ Occurs G .M3 ∧
      ¬ Occurs G .M4 ∧ ¬ Occurs G .M5 := by
  simp only [AvoidWeak, Occurs, Realizes, weakShape_iff_patterns]
  simp only [and_or_left, exists_or, not_or]

theorem avoidWeak_implies_avoidStrong {G : OrderedGraph n} (h : AvoidWeak G) : AvoidStrong G := by
  obtain ⟨h₁,h₂,h₃,_,h₅⟩ := avoidWeak_iff.mp h
  exact avoidStrong_iff.mpr ⟨h₁,h₂,h₃,h₅⟩

theorem M4_weak_only {a A b B c C : Nat} (h : Pattern.M4.shape a A b B c C) :
    WeakShape a A b B c C ∧ ¬ StrongShape a A b B c C := by
  rw [weakShape_iff_patterns, strongShape_iff_patterns]
  constructor
  · simp [h]
  · simp only [Pattern.shape, increasingSix] at *
    omega

theorem independent_iff_endpoints (a A b B : Nat) :
    Independent a A b B ↔ a < A ∧ b < B ∧ a < b ∧ A ≠ b ∧ A ≠ B := by
  unfold Independent Separated Crosses Nests
  omega

theorem matching3_iff_six_distinct (a A b B c C : Nat) :
    Matching3 a A b B c C ↔ a < A ∧ b < B ∧ c < C ∧ a < b ∧ b < c ∧
      [a,A,b,B,c,C].Nodup := by
  simp [Matching3, independent_iff_endpoints, List.nodup_cons]
  omega

end Problem16
