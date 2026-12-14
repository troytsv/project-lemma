module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part057

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7552 : Between 7552 7584 :=
  between_checked 7552 32 (by decide +kernel)
private theorem piece7584 : Between 7584 7616 :=
  between_checked 7584 32 (by decide +kernel)
private theorem piece7616 : Between 7616 7648 :=
  between_checked 7616 32 (by decide +kernel)
private theorem piece7648 : Between 7648 7680 :=
  between_checked 7648 32 (by decide +kernel)
theorem grid059 : Between 7552 7680 := (join (join piece7552 piece7584) (join piece7616 piece7648))
end Normalized014
