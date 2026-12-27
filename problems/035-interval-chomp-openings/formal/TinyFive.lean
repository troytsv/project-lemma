import TinyFiveRule
import TinyFiveS07
import TinyFiveS09
import TinyFiveQuiet
import QuietLengths

namespace Interval
open Rotor Rotor.Five

theorem fiveCuts (a : Nat) (lo : 18≤a) (e : a%2=0) :
    Silent a 5 (Physical.Board a 5) (7*a+3) ∧
    Silent a 5 (Physical.Board a 5) (9*a+4) := by
  have ha : Fits model a := by
    change 2*5≤a ∧ 8+10≤a ∧ a%2=(8+10)%2
    omega
  have rule := recurrence ha
  exact ⟨silence ha rule (by decide) (by decide) (fun _ => by change 3+1≤a+1; omega) scanS07,
    silence ha rule (by decide) (by decide) (fun _ => by change 4+1≤a+1; omega) scanS09⟩

theorem fiveEven (a : Nat) (lo : 18≤a) (e : a%2=0) :
    ∀ x, ¬JournalSix.opening a 5 x := by
  obtain ⟨small,big⟩ := fiveCuts a lo e
  have r : Region a 5 := by unfold Region; omega
  have full := fullAfter r (b:=7*a+3) (by omega)
  have suffix : Silent a 5 allPts (2*a+1) := by
    apply (Blocks.advance small full).mp
    rw [show 7*a+3+(2*a+1)=9*a+4 by omega]
    exact big
  exact doubleSilence r (by omega) (by omega) small suffix

#print axioms fiveCuts
#print axioms fiveEven

end Interval
