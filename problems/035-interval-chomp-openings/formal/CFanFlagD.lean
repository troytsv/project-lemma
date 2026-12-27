import CFanFlagData
import CFanFlag
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
set_option maxHeartbeats 0
theorem flag9 : StepLink flags9 flags10 id ⟨A57,A58,A59,A60,A61⟩ true :=
  stepLink (by decide +kernel)
theorem flag10 : StepLink flags10 flags11 (fun v=>hop A62 true v) ⟨A63,A64,A65,A66,A67⟩ false :=
  stepLink (by decide +kernel)
theorem flag11 : StepLink flags11 flags10 id ⟨A68,A69,A70,A71,A72⟩ true :=
  stepLink (by decide +kernel)
#print axioms flag11
end
end Current.Fan
