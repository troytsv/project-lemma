import CFanFlagData
import CFanFlag
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
set_option maxHeartbeats 0
theorem flag1 : StepLink flags1 flags2 id ⟨A14,A15,A16,A17,A18⟩ true :=
  stepLink (by decide +kernel)
theorem flag2 : StepLink flags2 flags3 id ⟨A19,A20,A21,A22,A23⟩ false :=
  stepLink (by decide +kernel)
theorem flag3 : StepLink flags3 flags4 id ⟨A24,A25,A26,A27,A28⟩ true :=
  stepLink (by decide +kernel)
theorem flag4 : StepLink flags4 flags5 (fun v=>hop A29 true v) ⟨A30,A31,A32,A33,A34⟩ false :=
  stepLink (by decide +kernel)
#print axioms flag4
end
end Current.Fan
