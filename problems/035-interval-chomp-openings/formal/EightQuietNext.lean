import EightQuiet
import EightQuietNextStep
namespace Interval.Eight.Quiet
noncomputable section
open Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
variable {a j t x y z i n b r d m w : Nat} {P Q : Board} {J : Mark}

theorem narrowG (lo:31≤a) (o:a%2=1) {j y : Nat} {P:Board}
    (l:14≤j) (u:j≤a-4) (t:y=2 ∨ y=3)
    (row:∀ z,z<a → (P z ↔ z≠j)) (cap:∀ z,P z→z<a+j) (gone:¬P a) :
    Play a 8 (Interval.Eight.Next.gTrig a) true (cut a 8 P y) :=
  common lo o (nextLaw lo) checkNext passNext l (by omega) t row cap gone
    (by intro h;omega) (by omega)

#print axioms narrowG

end
end Interval.Eight.Quiet

