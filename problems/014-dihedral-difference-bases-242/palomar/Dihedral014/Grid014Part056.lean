module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part054

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7168 : Between 7168 7200 :=
  between_checked 7168 32 (by decide +kernel)
private theorem piece7200 : Between 7200 7232 :=
  between_checked 7200 32 (by decide +kernel)
private theorem piece7232 : Between 7232 7264 :=
  between_checked 7232 32 (by decide +kernel)
private theorem piece7264 : Between 7264 7296 :=
  between_checked 7264 32 (by decide +kernel)
theorem grid056 : Between 7168 7296 := (join (join piece7168 piece7200) (join piece7232 piece7264))
end Normalized014
