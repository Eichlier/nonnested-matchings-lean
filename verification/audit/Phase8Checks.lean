import Problem16

open Problem16
namespace Phase8

/-- Audit certificate for the exact three exclusions in the manuscript's Lemma 4.1. -/
theorem paper41 {n : Nat} (G : OrderedGraph n) (g : MergeGap G)
    (m1 : ¬ Occurs G .M1) (m2 : ¬ Occurs G .M2) (m3 : ¬ Occurs G .M3) :
    ¬ Adj G (g.p+1) (g.p+2) ∧ commonCount G (g.p+1) (g.p+2) ≤ 2 := by
  have lp := (forward_bounds g.leftEdge).1
  have qr := (forward_bounds g.rightEdge).1
  have gap := g.space
  have inside {i j : Nat} (pi : g.p < i) (jq : j < g.q) (e : Forward G i j) : False := by
    have ij := (forward_bounds e).1
    exact m1 ⟨_,_,_,_,_,_,g.leftEdge,e,g.rightEdge,lp,pi,ij,jq,qr⟩
  have uv : ¬ Adj G (g.p+1) (g.p+2) := by
    rintro (e | e)
    · exact inside (by omega) gap e
    · exact inside (by omega) (by omega) e
  refine ⟨uv, Nat.le_of_not_lt ?_⟩
  intro many
  obtain ⟨x, hx, inc⟩ := ordered_sample (k := 3) (P := Common G (g.p+1) (g.p+2)) many
  have x01 := inc 0 1 (by decide)
  have x12 := inc 1 2 (by decide)
  by_cases left : x 1 ≤ g.p
  · have e := forward_of_adj_lt (by omega : x 0 < g.p+1) (Or.symm (hx 0).1)
    have f := forward_of_adj_lt (by omega : x 1 < g.p+2) (Or.symm (hx 1).2)
    exact m3 ⟨_,_,_,_,_,_,e,f,g.rightEdge,x01,by omega,by omega,gap,qr⟩
  by_cases right : g.q ≤ x 1
  · have e := forward_of_adj_lt (by omega : g.p+1 < x 1) (hx 1).1
    have f := forward_of_adj_lt (by omega : g.p+2 < x 2) (hx 2).2
    exact m2 ⟨_,_,_,_,_,_,g.leftEdge,e,f,lp,by omega,by omega,by omega,x12⟩
  · rcases (hx 1).1 with e | e
    · exact inside (by omega) (by omega) e
    · exact inside (by omega) (by omega) e

-- Translate the subtraction-free Lean bound to the paper's expression, including n=5.
example {n : Nat} (hn : 5 ≤ n) (G : OrderedGraph n) (h : ¬ Occurs G .M5) :
    edgeCount G ≤ 4*n - 10 := by
  have s := CP.Split.crossing_bound_by_split hn G h
  omega

example {n : Nat} (hn : 6 ≤ n) :
    ((∃ G : OrderedGraph n, AvoidWeak G ∧ edgeCount G = 2*n) ∧
     (∀ G : OrderedGraph n, AvoidWeak G → edgeCount G ≤ 2*n)) ∧
    ((∃ G : OrderedGraph n, AvoidStrong G ∧ edgeCount G = 2*n) ∧
     (∀ G : OrderedGraph n, AvoidStrong G → edgeCount G ≤ 2*n)) :=
  ⟨(maxima_of_capoyleasPach hn).2, (maxima_of_capoyleasPach hn).1⟩

#check @paper41
#check @Problem16.merge_local_strong
#check @Problem16.CP.Split.crossing_bound_by_split
#check @Problem16.maxima_of_capoyleasPach
#print axioms paper41
#print axioms Problem16.merge_local_strong
#print axioms Problem16.CP.Split.crossing_bound_by_split
#print axioms Problem16.maxima_of_capoyleasPach
end Phase8
