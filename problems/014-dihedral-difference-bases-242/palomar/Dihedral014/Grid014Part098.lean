module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part096

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12544 : Between 12544 12576 :=
  between_checked 12544 32 (by decide +kernel)
private theorem piece12576 : Between 12576 12608 :=
  between_checked 12576 32 (by decide +kernel)
private theorem piece12608 : Between 12608 12640 :=
  between_checked 12608 32 (by decide +kernel)
private theorem piece12640 : Between 12640 12672 :=
  between_checked 12640 32 (by decide +kernel)
theorem grid098 : Between 12544 12672 := (join (join piece12544 piece12576) (join piece12608 piece12640))
end Normalized014
