module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part056

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7424 : Between 7424 7456 :=
  between_checked 7424 32 (by decide +kernel)
private theorem piece7456 : Between 7456 7488 :=
  between_checked 7456 32 (by decide +kernel)
private theorem piece7488 : Between 7488 7520 :=
  between_checked 7488 32 (by decide +kernel)
private theorem piece7520 : Between 7520 7552 :=
  between_checked 7520 32 (by decide +kernel)
theorem grid058 : Between 7424 7552 := (join (join piece7424 piece7456) (join piece7488 piece7520))
end Normalized014
