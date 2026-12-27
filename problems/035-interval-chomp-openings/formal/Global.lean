import BothOdd
import Range
import EvenAnswers
import Transport
import Lock

/- Sufficient local proof obligations for the variable-offset result.
Only the odd/odd entry is unconditional here. The finite-offset
calculations and the remaining strategy arguments enter explicitly. -/
namespace Interval
open JournalSix

structure Inputs : Prop where
  small : ∀ a c, 0<c → c<a → 4*c≤a+3 →
    ((c≤7 ∨ (c=8 ∧ a%2=1) ∨ c=9) ∧ (c%2=0 ∨ a%2=0)) →
      ∀ x, opening a c x ↔ forecast a c x
  oddOffset : ∀ a c r m, Layers.Params a c r m → 10≤m → 3*m≤r →
    Screen.Tests a c r m
  evenEven : ∀ a c, EvenCut.Size a c → EvenCut.Guards a c ∧ EvenCut.Tests a c
  oddEven : ∀ a c, Rim.Size a c → Rim.Stages a c ∧ Rim.boundary a c

theorem assemble (h : Inputs) : classification := by
  intro a c pos lt wide
  by_cases oa : a%2=1
  · by_cases oc : c%2=1
    · exact oddLaw (by unfold Region; omega) oa oc
    by_cases high : 10≤c
    · have s : Rim.Size a c := ⟨high,by omega,by omega,oa⟩
      obtain ⟨g,b⟩ := h.oddEven a c s
      exact Rim.complete s g b
    exact h.small a c pos lt wide (by omega)
  by_cases ec : c%2=0
  · by_cases high : 8≤c
    · have s : EvenCut.Size a c := ⟨high,by omega,by omega,ec⟩
      obtain ⟨g,t⟩ := h.evenEven a c s
      exact EvenCut.complete s g t
    exact h.small a c pos lt wide (by omega)
  by_cases high : 11≤c
  · have s : Layers.Params a c (a-(c-1)) (c-1) :=
      ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega,by omega⟩
    exact Screen.rule s (by omega) (by omega)
      (h.oddOffset a c _ _ s (by omega) (by omega))
  exact h.small a c pos lt wide (by omega)

theorem starts (h : Inputs) (a c x : Nat) (pos : 0<c) (lt : c<a) (wide : 4*c≤a+3) :
    Physical.start a c x ↔
      (a%2=1 ∧ c%2=1 ∧ a≤x ∧ x≤2*a-c ∧ x%2=1) ∨
      (c=6 ∧ (a%2=1 ∧ x=11*a-8 ∨ a%2=0 ∧ x=16*a-26)) ∨
      (8≤c ∧ c%2=0 ∧ a%2=0 ∧ (x=15*a-4*c-1 ∨ x=16*a-4*c-2)) ∨
      (10≤c ∧ c%2=0 ∧ a%2=1 ∧ ∃ j, j+1<c/2 ∧ x=15*a-2*c-2+2*j) := by
  rw [← Physical.equiv lt, assemble h a c pos lt wide]
  unfold forecast
  constructor
  · rintro (w|w|w|w)
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inr ⟨by omega,by omega,by omega,
      (x+2*c+2-15*a)/2,by omega,by omega⟩))
  · rintro (w|w|w|⟨_,_,_,j,u,v⟩)
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inr (by omega)))

def uniform (d : Nat) : Prop :=
  ∀ a c, 0<c → c<a → 4*c≤a+d → (Wins a c .A (S a c) ↔ winner a c)

theorem tight (law : classification) (w : ¬Wins 20 6 .A (S 20 6)) (d : Nat) :
    uniform d ↔ d≤3 := by
  constructor
  · intro r
    by_cases ok : d≤3
    · exact ok
    exact False.elim (w ((r 20 6 (by decide) (by decide) (by omega)).mpr (.inr (.inl rfl))))
  · intro dr a c pos lt v
    exact resultOfList pos lt (law a c pos lt (by omega))

#print axioms assemble
#print axioms starts
#print axioms tight
end Interval
