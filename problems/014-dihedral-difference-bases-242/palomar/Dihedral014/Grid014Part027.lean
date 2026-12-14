module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part025

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3456 : Between 3456 3488 :=
  between_checked 3456 32 (by decide +kernel)
private theorem piece3488 : Between 3488 3520 :=
  between_checked 3488 32 (by decide +kernel)
private theorem piece3520 : Between 3520 3552 :=
  between_checked 3520 32 (by decide +kernel)
private theorem piece3552 : Between 3552 3584 :=
  between_checked 3552 32 (by decide +kernel)
theorem grid027 : Between 3456 3584 := (join (join piece3456 piece3488) (join piece3520 piece3552))
end Normalized014
