module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part081

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10624 : Between 10624 10656 :=
  between_checked 10624 32 (by decide +kernel)
private theorem piece10656 : Between 10656 10688 :=
  between_checked 10656 32 (by decide +kernel)
private theorem piece10688 : Between 10688 10720 :=
  between_checked 10688 32 (by decide +kernel)
private theorem piece10720 : Between 10720 10752 :=
  between_checked 10720 32 (by decide +kernel)
theorem grid083 : Between 10624 10752 := (join (join piece10624 piece10656) (join piece10688 piece10720))
end Normalized014
