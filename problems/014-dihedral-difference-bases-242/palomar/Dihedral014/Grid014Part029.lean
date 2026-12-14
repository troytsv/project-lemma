module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part027

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3712 : Between 3712 3744 :=
  between_checked 3712 32 (by decide +kernel)
private theorem piece3744 : Between 3744 3776 :=
  between_checked 3744 32 (by decide +kernel)
private theorem piece3776 : Between 3776 3808 :=
  between_checked 3776 32 (by decide +kernel)
private theorem piece3808 : Between 3808 3840 :=
  between_checked 3808 32 (by decide +kernel)
theorem grid029 : Between 3712 3840 := (join (join piece3712 piece3744) (join piece3776 piece3808))
end Normalized014
