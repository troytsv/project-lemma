module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part053

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7040 : Between 7040 7072 :=
  between_checked 7040 32 (by decide +kernel)
private theorem piece7072 : Between 7072 7104 :=
  between_checked 7072 32 (by decide +kernel)
private theorem piece7104 : Between 7104 7136 :=
  between_checked 7104 32 (by decide +kernel)
private theorem piece7136 : Between 7136 7168 :=
  between_checked 7136 32 (by decide +kernel)
theorem grid055 : Between 7040 7168 := (join (join piece7040 piece7072) (join piece7104 piece7136))
end Normalized014
