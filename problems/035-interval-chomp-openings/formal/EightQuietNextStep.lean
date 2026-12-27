import TinyEightNextEnd
import EightQuietWords
namespace Interval.Eight.Quiet
noncomputable section
open Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
variable {a j t x y z i n b r d m w : Nat} {P Q : Board} {J : Mark}

def nextData : Data := ⟨Interval.Eight.Next.lowGate,Cube.Next.p5,Cube.Next.p4,true⟩

theorem nextLaw (ha:31≤a) : Law a (Interval.Eight.Next.gTrig a) nextData := by
  constructor
  · intro Q m v p
    rw [Interval.Eight.Next.gTrig_read v,or_iff_left (by intro h;have := h.1;omega)]
    rfl
  intro Q m d v p h e z
  exact Cube.Next.read (by omega) h p e v.small v.read z

theorem checkNext : (set0 nextData).all (checkStep nextData)=true := by decide +kernel
theorem passNext : Pass nextData 1 := by unfold Pass;decide +kernel
#print axioms passNext
#print axioms checkNext
#print axioms nextLaw

end
end Interval.Eight.Quiet

