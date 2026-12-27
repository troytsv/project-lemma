import TinyNineRule
import TinyNineS07
import TinyNineQuiet
import FloorBound

namespace Interval
open Crank Crank.Nine

theorem nineCut (a : Nat) (lo : 34≤a) (e : a%2=0) :
    Silent a 9 (Physical.Board a 9) (7*a+11) := by
  have ha : Rotor.Fits model a := by
    change 2*9≤a ∧ 25+9≤a ∧ a%2=(25+9)%2
    omega
  rw [show 7*a+11=7*a+18-7 by omega]
  exact silence ha (by decide) (recurrence ha) (by decide) (by decide)
    (fun _ => by change 18+1≤a+1; omega) scanS07

theorem nineEven (a : Nat) (lo : 34≤a) (e : a%2=0) :
    ∀ x, ¬JournalSix.opening a 9 x := by
  have r : Region a 9 := by unfold Region; omega
  exact doubleSilence r (by omega) (by omega) (nineCut a lo e)
    (Layers.consecutive a 9 (by decide) (by omega) e (by decide))

#print axioms nineCut
#print axioms nineEven

end Interval
