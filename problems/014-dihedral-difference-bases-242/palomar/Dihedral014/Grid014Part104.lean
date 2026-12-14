module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part102

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13312 : Between 13312 13344 :=
  between_checked 13312 32 (by decide +kernel)
private theorem piece13344 : Between 13344 13376 :=
  between_checked 13344 32 (by decide +kernel)
private theorem piece13376 : Between 13376 13408 :=
  between_checked 13376 32 (by decide +kernel)
private theorem piece13408 : Between 13408 13440 :=
  between_checked 13408 32 (by decide +kernel)
theorem grid104 : Between 13312 13440 := (join (join piece13312 piece13344) (join piece13376 piece13408))
end Normalized014
