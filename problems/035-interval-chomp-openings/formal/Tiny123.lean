import Tiny123Small
import Tiny123Three
namespace Interval

/- Offsets 1–3. For the even, offset-three case we use the blocks of
García-Marco and Knauer (2018), Proposition 5.4, with the changed a+1
reply in Tiny.starters. -/
theorem tiny123 : ∀ a c, 0<c → c<a → 4*c≤a+3 → c≤3 →
    ∀ x, JournalSix.opening a c x ↔ forecast a c x := by
  intro a c h d u v x
  by_cases b : c=2
  · subst c
    exact iff_of_false (Tiny.two d x) (by unfold forecast;omega)
  by_cases e : a%2=1
  · exact oddLaw (by unfold Region;omega) e (by omega) x
  refine iff_of_false ?_ (by unfold forecast;omega)
  rcases (show c=1 ∨ c=3 by omega) with rfl|rfl
  · exact Tiny.one d (by omega) x
  exact Tiny.three (by omega) (by omega) x

#print axioms tiny123
end Interval

