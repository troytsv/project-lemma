module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part024

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3328 : Between 3328 3360 :=
  between_checked 3328 32 (by decide +kernel)
private theorem piece3360 : Between 3360 3392 :=
  between_checked 3360 32 (by decide +kernel)
private theorem piece3392 : Between 3392 3424 :=
  between_checked 3392 32 (by decide +kernel)
private theorem piece3424 : Between 3424 3456 :=
  between_checked 3424 32 (by decide +kernel)
theorem grid026 : Between 3328 3456 := (join (join piece3328 piece3360) (join piece3392 piece3424))
end Normalized014
