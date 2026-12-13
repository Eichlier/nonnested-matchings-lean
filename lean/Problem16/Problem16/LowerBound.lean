import Problem16.GlobalCounting

namespace Problem16

/-- Start with K₅; every later vertex joins precisely vertices 0 and 1. -/
def lowerGraph (n : Nat) : OrderedGraph n := fun e => e.right.val < 5 ∨ e.left.val < 2

theorem lower_forward (n a b : Nat) :
    Forward (lowerGraph n) a b ↔ a < b ∧ b < n ∧ (b < 5 ∨ a < 2) := by
  constructor
  · rintro ⟨e,he,rfl,rfl⟩
    exact ⟨e.ordered,e.right.isLt,he⟩
  · rintro ⟨ab,bn,edge⟩
    exact ⟨⟨⟨a,by omega⟩,⟨b,bn⟩,ab⟩,edge,rfl,rfl⟩

theorem lower_avoids_weak (n : Nat) : AvoidWeak (lowerGraph n) := by
  rintro ⟨a,A,b,B,c,C,_,_,last,weak⟩
  have tail := ((lower_forward ..).mp last).2.2
  rcases (weakShape_iff_patterns ..).mp weak with h|h|h|h|h <;>
    simp only [Pattern.shape,increasingSix] at h <;> omega

theorem lower_avoids_strong (n : Nat) : AvoidStrong (lowerGraph n) :=
  avoidWeak_implies_avoidStrong (lower_avoids_weak n)

private theorem initial_clique_count {n : Nat} (hn : 5 ≤ n) :
    matrixCount (lowerGraph n) 5 id = 10 := by
  calc
    _ = sumBelow 5 (fun i => sumBelow 5 (fun j => indicator (i < j))) := by
      apply sum_congr
      intro i _
      apply sum_congr
      intro j hj
      simp [lower_forward, hj, show j < n by omega]
    _ = 10 := by simp (config := {decide := true}) [sumBelow,indicator]

theorem lower_edge_count {n : Nat} (hn : 5 ≤ n) : edgeCount (lowerGraph n) = 2*n := by
  have prefixCount (d : Nat) (bound : 5+d ≤ n) :
      matrixCount (lowerGraph n) (5+d) id = 2*(5+d) := by
    induction d with
    | zero => exact initial_clique_count hn
    | succ d ih =>
      let k := 5+d
      have hkn : k < n := by dsimp [k]; omega
      have five : 5 ≤ k := by dsimp [k]; omega
      change matrixCount (lowerGraph n) (k+1) id = 2*(k+1)
      rw [matrix_append]
      have col : sumBelow k (fun i => indicator (Adj (lowerGraph n) k i)) =
          sumBelow k (fun i => indicator (i < 2)) := by
        apply sum_congr
        intro i hi
        simp [Adj,lower_forward,hi,Nat.not_lt_of_ge (Nat.le_of_lt hi),
          hkn,Nat.not_lt_of_ge five]
      rw [col,sum_threshold]
      have prev : matrixCount (lowerGraph n) k id = 2*k := ih (by omega)
      omega
  obtain ⟨d,hd⟩ : ∃ d, n = 5+d := ⟨n-5,by omega⟩
  have ans := prefixCount d (by omega)
  rwa [← hd] at ans

theorem lower_witness {n : Nat} (hn : 5 ≤ n) :
    ∃ G : OrderedGraph n, AvoidWeak G ∧ AvoidStrong G ∧ edgeCount G = 2*n :=
  ⟨lowerGraph n,lower_avoids_weak n,lower_avoids_strong n,lower_edge_count hn⟩

end Problem16
