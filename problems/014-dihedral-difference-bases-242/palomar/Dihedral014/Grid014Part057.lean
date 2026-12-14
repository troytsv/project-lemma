module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part055

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7296 : Between 7296 7328 :=
  between_checked 7296 32 (by decide +kernel)
private theorem piece7328 : Between 7328 7360 :=
  between_checked 7328 32 (by decide +kernel)
private theorem piece7360 : Between 7360 7392 :=
  between_checked 7360 32 (by decide +kernel)
private theorem piece7392 : Between 7392 7424 :=
  between_checked 7392 32 (by decide +kernel)
theorem grid057 : Between 7296 7424 := (join (join piece7296 piece7328) (join piece7360 piece7392))
end Normalized014
