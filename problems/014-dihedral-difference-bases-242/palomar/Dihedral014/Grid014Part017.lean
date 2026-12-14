module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part015

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2176 : Between 2176 2208 :=
  between_checked 2176 32 (by decide +kernel)
private theorem piece2208 : Between 2208 2240 :=
  between_checked 2208 32 (by decide +kernel)
private theorem piece2240 : Between 2240 2272 :=
  between_checked 2240 32 (by decide +kernel)
private theorem piece2272 : Between 2272 2304 :=
  between_checked 2272 32 (by decide +kernel)
theorem grid017 : Between 2176 2304 := (join (join piece2176 piece2208) (join piece2240 piece2272))
end Normalized014
