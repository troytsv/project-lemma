import NearLineMiddleProtectedHingeNeutral
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def FinalBurstLaw (a c : Nat) := ∀ {P r t}, Split a c r P → Neutral a c P →
  2≤t → t<r → t%2=0 → Anchor.far a c (cut a c P (a+t))%2=0 →
  (¬P (3*a-1) ∨ ∀ i,i<c-2 → P (a+i)) → ¬goodAt a c off P (a+t)
end
end NearPass.Hinge
