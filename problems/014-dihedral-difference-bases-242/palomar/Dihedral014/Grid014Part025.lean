module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part023

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3200 : Between 3200 3232 :=
  between_checked 3200 32 (by decide +kernel)
private theorem piece3232 : Between 3232 3264 :=
  between_checked 3232 32 (by decide +kernel)
private theorem piece3264 : Between 3264 3296 :=
  between_checked 3264 32 (by decide +kernel)
private theorem piece3296 : Between 3296 3328 :=
  between_checked 3296 32 (by decide +kernel)
theorem grid025 : Between 3200 3328 := (join (join piece3200 piece3232) (join piece3264 piece3296))
end Normalized014
