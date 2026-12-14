module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part111

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece14464 : Between 14464 14496 :=
  between_checked 14464 32 (by decide +kernel)
private theorem piece14496 : Between 14496 14528 :=
  between_checked 14496 32 (by decide +kernel)
private theorem piece14528 : Between 14528 14560 :=
  between_checked 14528 32 (by decide +kernel)
private theorem piece14560 : Between 14560 14592 :=
  between_checked 14560 32 (by decide +kernel)
theorem grid113 : Between 14464 14592 := (join (join piece14464 piece14496) (join piece14528 piece14560))
end Normalized014
