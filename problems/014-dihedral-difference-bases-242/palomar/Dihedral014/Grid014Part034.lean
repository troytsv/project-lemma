module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part032

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4352 : Between 4352 4384 :=
  between_checked 4352 32 (by decide +kernel)
private theorem piece4384 : Between 4384 4416 :=
  between_checked 4384 32 (by decide +kernel)
private theorem piece4416 : Between 4416 4448 :=
  between_checked 4416 32 (by decide +kernel)
private theorem piece4448 : Between 4448 4480 :=
  between_checked 4448 32 (by decide +kernel)
theorem grid034 : Between 4352 4480 := (join (join piece4352 piece4384) (join piece4416 piece4448))
end Normalized014
