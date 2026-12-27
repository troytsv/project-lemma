import TinyFiveSevenRule
import TinyFiveSevenS07
import TinyFiveQuiet
import FloorBound

namespace Interval
open Rotor Rotor.Seven

theorem sevenCut (a : Nat) (lo : 26≤a) (e : a%2=0) :
    Silent a 7 (Physical.Board a 7) (7*a+7) := by
  have ha : Fits model a := by
    change 2*7≤a ∧ 12+14≤a ∧ a%2=(12+14)%2
    omega
  exact silence ha (recurrence ha) (by decide) (by decide)
    (fun _ => by change 7+1≤a+1; omega) scanS07

theorem sevenEven (a : Nat) (lo : 26≤a) (e : a%2=0) :
    ∀ x, ¬JournalSix.opening a 7 x := by
  have r : Region a 7 := by unfold Region; omega
  exact doubleSilence r (by omega) (by omega) (sevenCut a lo e)
    (Layers.consecutive a 7 (by decide) (by omega) e (by decide))

#print axioms sevenCut
#print axioms sevenEven

end Interval
