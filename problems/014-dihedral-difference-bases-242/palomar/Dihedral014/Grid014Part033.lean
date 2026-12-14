module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part031

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4224 : Between 4224 4256 :=
  between_checked 4224 32 (by decide +kernel)
private theorem piece4256 : Between 4256 4288 :=
  between_checked 4256 32 (by decide +kernel)
private theorem piece4288 : Between 4288 4320 :=
  between_checked 4288 32 (by decide +kernel)
private theorem piece4320 : Between 4320 4352 :=
  between_checked 4320 32 (by decide +kernel)
theorem grid033 : Between 4224 4352 := (join (join piece4224 piece4256) (join piece4288 piece4320))
end Normalized014
