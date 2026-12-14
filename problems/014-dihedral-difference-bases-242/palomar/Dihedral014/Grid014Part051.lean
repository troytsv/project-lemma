module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part049

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6528 : Between 6528 6560 :=
  between_checked 6528 32 (by decide +kernel)
private theorem piece6560 : Between 6560 6592 :=
  between_checked 6560 32 (by decide +kernel)
private theorem piece6592 : Between 6592 6624 :=
  between_checked 6592 32 (by decide +kernel)
private theorem piece6624 : Between 6624 6656 :=
  between_checked 6624 32 (by decide +kernel)
theorem grid051 : Between 6528 6656 := (join (join piece6528 piece6560) (join piece6592 piece6624))
end Normalized014
