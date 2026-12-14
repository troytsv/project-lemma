module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part026

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3584 : Between 3584 3616 :=
  between_checked 3584 32 (by decide +kernel)
private theorem piece3616 : Between 3616 3648 :=
  between_checked 3616 32 (by decide +kernel)
private theorem piece3648 : Between 3648 3680 :=
  between_checked 3648 32 (by decide +kernel)
private theorem piece3680 : Between 3680 3712 :=
  between_checked 3680 32 (by decide +kernel)
theorem grid028 : Between 3584 3712 := (join (join piece3584 piece3616) (join piece3648 piece3680))
end Normalized014
