import AtlasLaw
import ReadSix
import ReadOddOffsets
import RotorFour
import ReadSharp

namespace Interval.Atlas
open JournalSix

variable {a c : Nat}

theorem exceptEight (p : 0<c) (lt : c<a) (w : 4*c≤a+3)
    (safe : c≠8 ∨ a%2=0) (x : Nat) :
    opening a c x ↔ forecast a c x := by
  by_cases h : 10≤c
  · exact CheckLarge.law h w x
  by_cases o : c%2=1
  · exact CheckOddOffsets.law lt o (.inr (.inl w)) x
  rcases show c=2 ∨ c=4 ∨ c=6 ∨ c=8 by omega with rfl|rfl|rfl|rfl
  · exact tiny123 a 2 p lt w (by decide) x
  · exact iff_of_false (Rotor.noFour a (by omega) x) (by unfold forecast;omega)
  · exact CheckSix.law (by omega) x
  rw [CheckEven.exactTwo ⟨by decide,by omega,by omega,rfl⟩,forecast];omega

theorem boundary : Onset.boundary := by
  intro c h e
  by_cases t : c=6
  · subst c; exact Twenty.low
  exact EvenG.LastFront.Reef.low (by omega) e

def Eight : Prop := ∀ a, 29≤a → a%2=1 → ∀ x, ¬opening a 8 x

theorem remainder : classification ↔ Eight := by
  constructor
  · intro f a h o x
    rw [f _ _ (by decide) (by omega) (by omega),forecast];omega
  intro h a c p l w x
  by_cases s : c≠8 ∨ a%2=0
  · exact exceptEight p l w s x
  have ec : c=8 := by omega
  subst c
  exact iff_of_false (h a (by omega) (by omega) x) (by unfold forecast;omega)

theorem joint (h : Eight) :
    Literal ∧ (∀ c t, 6≤c → c%2=0 →
      ((Onset.correctFrom c t ↔ 4*c≤t+3) ∧ (Onset.startsAt c t ↔ 4*c≤t+3))) := by
  have l := remainder.mpr h
  exact ⟨literal l,fun c t s e => Onset.sharp l s e (boundary c s e) t⟩

#print axioms exceptEight
#print axioms boundary
#print axioms remainder
#print axioms joint
end Interval.Atlas
