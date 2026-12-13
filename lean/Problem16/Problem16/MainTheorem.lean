import Problem16.LongEdgeBound
import Problem16.LowerBound

namespace Problem16

theorem caseA_upper (long : LongBound3) {n : Nat} (hn : 6 ≤ n)
    (G : OrderedGraph n) (h : AvoidStrong G) (few : shortCount G ≤ 7) :
    edgeCount G ≤ 2*n := by
  have noM5 := (avoidStrong_iff.mp h).2.2.2
  have bound := long hn G noM5
  rw [short_add_long]
  omega

/-- One-step induction for either avoidance class, with its own merge-closure proof. -/
private theorem upper_induction (long : LongBound3)
    (P : {n : Nat} → OrderedGraph n → Prop)
    (toStrong : ∀ {n} {G : OrderedGraph n}, P G → AvoidStrong G)
    (closed : ∀ {n} {G : OrderedGraph (n+1)} (u : Fin n), P G → P (mergeAdjacent G u))
    {n : Nat} (hn : 5 ≤ n) (G : OrderedGraph n) (h : P G) : edgeCount G ≤ 2*n := by
  have upper (d : Nat) : ∀ H : OrderedGraph (5+d), P H → edgeCount H ≤ 2*(5+d) := by
    induction d with
    | zero => exact fun H _ => five_vertex_bound H
    | succ d ih =>
      intro H ok
      by_cases few : shortCount H ≤ 7
      · exact caseA_upper long (by omega) H (toStrong ok) few
      · have total := (strong_short_bounds (toStrong ok)).2.2
        have eight : shortCount H = 8 := by omega
        obtain ⟨u,noEdge,fewNeighbors,_⟩ := selected_merge_no_internal H (toStrong ok) eight
        have loss := merge_loss_le_two H u noEdge fewNeighbors
        have smaller := ih (mergeAdjacent H u) (closed u ok)
        omega
  obtain ⟨d,rfl⟩ : ∃ d, n = 5+d := ⟨n-5,by omega⟩
  exact upper d G h

theorem strong_upper_of_longBound (long : LongBound3) {n : Nat} (hn : 6 ≤ n)
    (G : OrderedGraph n) (h : AvoidStrong G) : edgeCount G ≤ 2*n :=
  upper_induction long (@AvoidStrong) (fun h => h) (fun u => merge_preserves_strong u)
    (by omega) G h

theorem weak_upper_of_longBound (long : LongBound3) {n : Nat} (hn : 6 ≤ n)
    (G : OrderedGraph n) (h : AvoidWeak G) : edgeCount G ≤ 2*n :=
  upper_induction long (@AvoidWeak) avoidWeak_implies_avoidStrong (fun u => merge_preserves_weak u)
    (by omega) G h

/-- Express the maximum by attainment and the universal upper bound. -/
def IsMaximumSize {n : Nat} (P : OrderedGraph n → Prop) (m : Nat) : Prop :=
  (∃ G, P G ∧ edgeCount G = m) ∧ ∀ G, P G → edgeCount G ≤ m

theorem strong_maximum_of_longBound (long : LongBound3) {n : Nat} (hn : 6 ≤ n) :
    IsMaximumSize (AvoidStrong (n := n)) (2*n) :=
  ⟨⟨lowerGraph n,lower_avoids_strong n,lower_edge_count (by omega)⟩,
    strong_upper_of_longBound long hn⟩

theorem weak_maximum_of_longBound (long : LongBound3) {n : Nat} (hn : 6 ≤ n) :
    IsMaximumSize (AvoidWeak (n := n)) (2*n) :=
  ⟨⟨lowerGraph n,lower_avoids_weak n,lower_edge_count (by omega)⟩,
    weak_upper_of_longBound long hn⟩

/-- Both extrema are attained, with no external crossing-bound premise. -/
theorem maxima_of_capoyleasPach {n : Nat} (hn : 6 ≤ n) :
    IsMaximumSize (AvoidStrong (n := n)) (2*n) ∧ IsMaximumSize (AvoidWeak (n := n)) (2*n) :=
  ⟨strong_maximum_of_longBound longBound3 hn,
   weak_maximum_of_longBound longBound3 hn⟩

/-- A dependency-free check of the first order in the claimed range. -/
theorem six_maxima : IsMaximumSize (AvoidStrong (n := 6)) 12 ∧
    IsMaximumSize (AvoidWeak (n := 6)) 12 := by
  have upper (G : OrderedGraph 6) (h : AvoidStrong G) : edgeCount G ≤ 12 := by
    by_cases few : shortCount G ≤ 7
    · have long := six_long_bound G (avoidStrong_iff.mp h).2.2.2
      rw [short_add_long]
      omega
    · have allShort := (strong_short_bounds h).2.2
      obtain ⟨u,miss,c,_⟩ := selected_merge_no_internal G h (by omega)
      have loss := merge_loss_le_two G u miss c
      have base := five_vertex_bound (mergeAdjacent G u)
      omega
  obtain ⟨G,hw,hs,count⟩ := lower_witness (n := 6) (by decide)
  exact ⟨⟨⟨G,hs,count⟩,upper⟩,
    ⟨⟨G,hw,count⟩,fun H h => upper H (avoidWeak_implies_avoidStrong h)⟩⟩

end Problem16
