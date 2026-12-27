import RotorFourOddRule
import RotorFourOddScan
import RotorFourEvenRule
import RotorFourEvenSmall
import RotorFourEvenScan
import EvenRayClose
import PairedCut

namespace Interval.Rotor
open JournalSix

namespace FourOdd
theorem lower {a : Nat} (lo : 13≤a) (p : a%2=1) :
    Silent a 4 (Physical.Board a 4) (8*a-4) := by
  have ha : Fits model a := by
    change 2*4≤a ∧ 4+9≤a ∧ a%2=(4+9)%2
    omega
  rw [show 8*a-4=7*a+(a-4) by omega]
  exact rightSilence (b:=7) (d:=4) ha (recurrence ha)
    (by decide) (by decide) (by decide) (fun _ => by change a-4+1≤a+1; omega) scanOdd
end FourOdd

namespace FourEven
theorem lower {a : Nat} (lo : 14≤a) (p : a%2=0) :
    Silent a 4 (Physical.Board a 4) (10*a-11) := by
  have ha : Fits model a := by
    change 2*4≤a ∧ 4+10≤a ∧ a%2=(4+10)%2
    omega
  rw [show 10*a-11=9*a+(a-11) by omega]
  by_cases z : a=14
  · subst a
    exact silence (b:=9) (t:=3) ha (noLoop (by decide) (recurrence ha))
      (by decide) (by decide) (fun _ => by decide) scanShort
  have hb : Fits (plus model) a := by
    change 2*4≤a ∧ 4+(10+2)≤a ∧ a%2=(4+(10+2))%2
    omega
  exact rightSilence (b:=9) (d:=11) hb (unroll hb (recurrence ha))
    (by decide) (by decide) (by decide) (fun _ => by change a-11+1≤a+1; omega) scanEven
end FourEven

theorem noFour (a : Nat) (lo : 13≤a) : ∀ x, ¬opening a 4 x := by
  have r : Region a 4 := by unfold Region; omega
  by_cases p : a%2=1
  · exact doubleSilence r (by omega) (by omega) (FourOdd.lower lo p)
      (Layers.Ray.evenTail (by decide) (by omega) p (by decide))
  have s := FourEven.lower (a:=a) (by omega) (by omega)
  have h := tailOff (b:=10*a-11) r (by omega) (.inr (by decide)) (by omega)
    (fun Q f _ => s Q f)
  rintro x ⟨mem,pos,child⟩
  exact exclusive h (.choose x mem pos child)

theorem noFourLiteral : ∀ a : Nat, 13≤a → ∀ x,
    ¬(S a 4 x ∧ x ≠ 0 ∧ Wins a 4 .B (remaining a 4 (S a 4) x)) := noFour

#check noFour
#check noFourLiteral
#print axioms FourOdd.lower
#print axioms FourEven.lower
#print axioms noFour
#print axioms noFourLiteral
end Interval.Rotor
