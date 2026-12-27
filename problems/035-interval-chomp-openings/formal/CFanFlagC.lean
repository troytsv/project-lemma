import CFanFlagData
import CFanFlag
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
set_option maxHeartbeats 0
theorem flag5 : StepLink flags5 flags6 id ⟨A35,A36,A37,A38,A39⟩ true :=
  stepLink (by decide +kernel)
theorem flag6 : StepLink flags6 flags7 (fun v=>hop A40 true v) ⟨A41,A42,A43,A44,A45⟩ false :=
  stepLink (by decide +kernel)
theorem flag7 : StepLink flags7 flags8 id ⟨A46,A47,A48,A49,A50⟩ true :=
  stepLink (by decide +kernel)
theorem flag8 : StepLink flags8 flags9 (fun v=>hop A51 true v) ⟨A52,A53,A54,A55,A56⟩ false :=
  stepLink (by decide +kernel)
#print axioms flag8
end
end Current.Fan
