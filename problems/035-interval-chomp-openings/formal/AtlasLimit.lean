import AtlasExcept
import TinyEight

namespace Interval.Atlas
open JournalSix
variable {a c : Nat}

/-- The remaining finite boundary is a single original game. -/
theorem almost (p : 0<c) (l : c<a) (w : 4*c≤a+3) (b : a≠29 ∨ c≠8) (x:Nat) :
    opening a c x ↔ forecast a c x := by
  by_cases e : c≠8 ∨ a%2=0
  · exact exceptEight p l w e x
  have : c=8 := by omega
  subst c
  exact iff_of_false (eightOdd a (by omega) (by omega) x) (by unfold forecast;omega)

theorem oneLeft : classification ↔ ∀ x, ¬opening 29 8 x := by
  constructor
  · intro h
    exact remainder.mp h 29 (by decide) (by decide)
  intro u a c p l w x
  by_cases b : a≠29 ∨ c≠8
  · exact almost p l w b x
  obtain ⟨rfl,rfl⟩ : a=29 ∧ c=8 := by omega
  exact iff_of_false (u x) (by unfold forecast;omega)

theorem eventual : ∀ a c : Nat, 0<c → c<a → 4*c≤a+3 → (a≠29 ∨ c≠8) →
    (Wins a c .A (S a c) ↔ (c%2=1 ∧ a%2=1) ∨ c=6 ∨ (c=8 ∧ a%2=0) ∨
      (c%2=0 ∧ 10≤c)) ∧
    (Wins a c .B (S a c) ↔ (c%2=1 ∧ a%2=0) ∨ c=2 ∨ c=4 ∨ (c=8 ∧ a%2=1)) ∧
    (∀ x,
      (0<x ∧ (∃ L:List Nat,L.sum=x ∧ ∀ g∈L,a≤g ∧ g≤2*a-c) ∧
        Physical.Lost a c (fun y => (0<y ∧ Physical.Sum a c y) ∧
          (y<x ∨ ¬∃ T:List Nat,T.sum=y-x ∧ ∀ h∈T,a≤h ∧ h≤2*a-c))) ↔
     (c%2=1 ∧ a%2=1 ∧ a≤x ∧ x≤2*a-c ∧ x%2=1) ∨
     (c=6 ∧ ((a%2=1 ∧ x=11*a-8) ∨ (a%2=0 ∧ x=16*a-26))) ∨
     (c%2=0 ∧ 8≤c ∧ a%2=0 ∧ (x=15*a-4*c-1 ∨ x=16*a-4*c-2)) ∨
     (c%2=0 ∧ 10≤c ∧ a%2=1 ∧ ∃ j, j+1<c/2 ∧ x=15*a-2*c-2+2*j)) := by
  intro a c p l w b
  have e := almost p l w b
  have v := won (a:=a) (c:=c) (by unfold Region;omega) e
  refine ⟨v.1.trans (by unfold winner;omega),v.2.trans (by unfold winner;omega),?_⟩
  intro x
  rw [←and_assoc]
  exact (Physical.equiv l).symm.trans ((e x).trans (openingRule a c x l))

#print axioms eventual
#print axioms oneLeft
end Interval.Atlas
