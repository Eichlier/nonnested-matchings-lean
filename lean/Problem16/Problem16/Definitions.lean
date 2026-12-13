import Std

namespace Problem16

/-- A possible undirected edge on the linearly ordered vertices, stored left to right. -/
structure Edge (n : Nat) where
  left : Fin n
  right : Fin n
  ordered : left < right

/-- Each possible edge is either present or absent. -/
abbrev OrderedGraph (n : Nat) := Edge n → Prop

namespace Edge

variable {n : Nat}

def length (e : Edge n) : Nat := e.right.val - e.left.val

def IsShort (e : Edge n) : Prop := e.length = 1 ∨ e.length = 2

def IsLong (e : Edge n) : Prop := 3 ≤ e.length

/-- The strict ordering of endpoints rules out length zero. -/
theorem isLong_iff_not_isShort (e : Edge n) : e.IsLong ↔ ¬ e.IsShort := by
  have h : e.left.val < e.right.val := e.ordered
  unfold IsLong IsShort length
  omega

end Edge

variable {n : Nat}

/-- Paper coordinates minus one. Out-of-range coordinates cannot witness an edge. -/
def Forward (G : OrderedGraph n) (i j : Nat) : Prop :=
  ∃ e : Edge n, G e ∧ e.left.val = i ∧ e.right.val = j

def Adj (G : OrderedGraph n) (i j : Nat) : Prop := Forward G i j ∨ Forward G j i

/-- Increasing enumeration of the positions satisfying P. -/
noncomputable def positions (n : Nat) (P : Nat → Prop) : List Nat := by
  classical
  exact (List.range n).filter (fun i => decide (P i))

noncomputable def lengthCount (G : OrderedGraph n) (d : Nat) : Nat :=
  (positions n (fun i => Forward G i (i+d))).length

noncomputable def shortCount (G : OrderedGraph n) : Nat := lengthCount G 1 + lengthCount G 2

theorem forward_bounds {G : OrderedGraph n} {i j : Nat} (h : Forward G i j) :
    i < j ∧ j < n := by
  obtain ⟨e, _, rfl, rfl⟩ := h
  exact ⟨e.ordered, e.right.isLt⟩

theorem mem_positions {P : Nat → Prop} {i : Nat} :
    i ∈ positions n P ↔ i < n ∧ P i := by
  classical
  simp [positions]

theorem positions_sorted (P : Nat → Prop) : (positions n P).Pairwise (· < ·) := by
  classical
  exact List.pairwise_lt_range.filter _

/-- The coordinate interface and the original edge predicate agree on every edge. -/
theorem forward_iff_edge (G : OrderedGraph n) (e : Edge n) :
    Forward G e.left.val e.right.val ↔ G e := by
  constructor
  · rintro ⟨⟨l,r,h⟩, present, hl, hr⟩
    cases e with
    | mk a b _ =>
      have lEq : l = a := Fin.ext hl
      have rEq : r = b := Fin.ext hr
      subst l
      subst r
      exact present
  · intro h
    exact ⟨e,h,rfl,rfl⟩

/-- For fixed length, an edge is counted once, at its unique left endpoint. -/
theorem mem_length_positions_iff (G : OrderedGraph n) (i d : Nat) :
    i ∈ positions n (fun j => Forward G j (j+d)) ↔
      ∃ e : Edge n, G e ∧ e.left.val = i ∧ e.length = d := by
  rw [mem_positions]
  constructor
  · rintro ⟨_, e, ge, hl, hr⟩
    exact ⟨e,ge,hl,by unfold Edge.length; omega⟩
  · rintro ⟨e,ge,hl,hd⟩
    have ho : e.left.val < e.right.val := e.ordered
    have hi := e.left.isLt
    unfold Edge.length at hd
    exact ⟨by omega, e, ge, hl, by omega⟩

end Problem16
