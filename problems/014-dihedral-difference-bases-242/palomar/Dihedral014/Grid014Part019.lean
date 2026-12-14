module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part017

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2432 : Between 2432 2464 :=
  between_checked 2432 32 (by decide +kernel)
private theorem piece2464 : Between 2464 2496 :=
  between_checked 2464 32 (by decide +kernel)
private theorem piece2496 : Between 2496 2528 :=
  between_checked 2496 32 (by decide +kernel)
private theorem piece2528 : Between 2528 2560 :=
  between_checked 2528 32 (by decide +kernel)
theorem grid019 : Between 2432 2560 := (join (join piece2432 piece2464) (join piece2496 piece2528))
end Normalized014
