import Problem16

open Problem16

#print Problem16.IsMaximumSize
#print Problem16.maxima_of_capoyleasPach
#print Problem16.capoyleasPach3
#print Problem16.longBound3

namespace IndependentPhaseFive

theorem expectedSignature : ∀ {n : Nat}, 6 ≤ n →
    IsMaximumSize (AvoidStrong (n := n)) (2 * n) ∧
    IsMaximumSize (AvoidWeak (n := n)) (2 * n) := @maxima_of_capoyleasPach

theorem strongAttains {n : Nat} (hn : 6 ≤ n) :
    ∃ G : OrderedGraph n, AvoidStrong G ∧ edgeCount G = 2 * n :=
  (maxima_of_capoyleasPach hn).1.1

theorem strongBounds {n : Nat} (hn : 6 ≤ n) :
    ∀ G : OrderedGraph n, AvoidStrong G → edgeCount G ≤ 2 * n :=
  (maxima_of_capoyleasPach hn).1.2

theorem weakAttains {n : Nat} (hn : 6 ≤ n) :
    ∃ G : OrderedGraph n, AvoidWeak G ∧ edgeCount G = 2 * n :=
  (maxima_of_capoyleasPach hn).2.1

theorem weakBounds {n : Nat} (hn : 6 ≤ n) :
    ∀ G : OrderedGraph n, AvoidWeak G → edgeCount G ≤ 2 * n :=
  (maxima_of_capoyleasPach hn).2.2

example : IsMaximumSize (AvoidStrong (n := 6)) 12 ∧
    IsMaximumSize (AvoidWeak (n := 6)) 12 := maxima_of_capoyleasPach (by decide)

#check @strongAttains
#check @strongBounds
#check @weakAttains
#check @weakBounds
#print axioms Problem16.maxima_of_capoyleasPach
#print axioms strongAttains
#print axioms strongBounds
#print axioms weakAttains
#print axioms weakBounds
#print axioms Problem16.capoyleasPach3
#print axioms Problem16.longBound3

end IndependentPhaseFive
