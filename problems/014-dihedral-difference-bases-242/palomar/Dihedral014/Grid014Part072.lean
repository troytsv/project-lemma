module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part070

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9216 : Between 9216 9248 :=
  between_checked 9216 32 (by decide +kernel)
private theorem piece9248 : Between 9248 9280 :=
  between_checked 9248 32 (by decide +kernel)
private theorem piece9280 : Between 9280 9312 :=
  between_checked 9280 32 (by decide +kernel)
private theorem piece9312 : Between 9312 9344 :=
  between_checked 9312 32 (by decide +kernel)
theorem grid072 : Between 9216 9344 := (join (join piece9216 piece9248) (join piece9280 piece9312))
end Normalized014
