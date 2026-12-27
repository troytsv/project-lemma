import WeftResult
import TinySixShortOddRule
import TinySixEvenRule
import Twenty

namespace CheckSix
open JournalSix Interval

variable {a : Nat}

theorem exactStart (h : (a%2=1 ∧ 15≤a) ∨ (a%2=0 ∧ 22≤a)) (x : Nat) :
    opening a 6 x ↔ x=(if a%2=1 then 11*a-8 else 16*a-26) := by
  rcases h with ⟨o,l⟩|⟨e,l⟩
  · rw [ite_eq_left o]
    exact Rotor.SixShortOdd.exactOpening l o x
  rw [ite_eq_right (by omega : ¬a%2=1)]
  by_cases b : a≤52
  · exact Rotor.Weft.exactOpening l b e x
  exact Rotor.SixEven.exactOpening (by omega) e x

theorem law (h : 21≤a) (x : Nat) : opening a 6 x ↔ forecast a 6 x := by
  rw [exactStart (by omega),forecast]
  split <;> omega

theorem edge (t : Nat) :
    (Onset.correctFrom 6 t ↔ 21≤t) ∧ (Onset.startsAt 6 t ↔ 21≤t) := by
  have h := Onset.sharpAt (c:=6) (fun _ w => law (by omega)) (by decide) rfl Twenty.low t
  exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩

theorem raw : (∀ a x : Nat, (a%2=1 ∧ 15≤a) ∨ (a%2=0 ∧ 22≤a) →
    ((0<x ∧ (∃ L:List Nat, L.sum=x ∧ ∀ g∈L, a≤g ∧ g≤2*a-6) ∧
        Physical.Lost a 6 (fun y => (0<y ∧ Physical.Sum a 6 y) ∧
          (y<x ∨ ¬∃ T:List Nat, T.sum=y-x ∧ ∀ d∈T, a≤d ∧ d≤2*a-6))) ↔
      x=(if a%2=1 then 11*a-8 else 16*a-26))) ∧
    (Wins 20 6 .B (S 20 6) ∧ ¬∃ x, Physical.start 20 6 x) ∧
    (∀ t : Nat, (∀ a, 6<a → t≤a → ∃ x, Physical.start a 6 x) ↔ 21≤t) := by
  refine ⟨?_,Twenty.outcome,?_⟩
  · intro a x h
    rw [←and_assoc]
    exact (Physical.equiv (by omega : 6<a)).symm.trans (exactStart h x)
  intro t
  constructor
  · intro f
    by_cases t₀ : 21≤t
    · exact t₀
    exact False.elim (Twenty.outcome.2 (f 20 (by decide) (by omega)))
  intro h a l w
  exact ⟨_, (Physical.equiv l).mp ((exactStart (by omega) _).mpr rfl)⟩

#print axioms exactStart
#print axioms law
#print axioms edge
#print axioms raw
end CheckSix
