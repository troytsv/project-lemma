import CFanFlagData
import CFanFlag
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
set_option maxHeartbeats 0
theorem flag0 : StepLink flags0 flags1 id ⟨A9,A10,A11,A12,A13⟩ false :=
  stepLink (by decide +kernel)
#print axioms flag0
end
end Current.Fan
