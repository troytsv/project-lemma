module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part018

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2560 : Between 2560 2592 :=
  between_checked 2560 32 (by decide +kernel)
private theorem piece2592 : Between 2592 2624 :=
  between_checked 2592 32 (by decide +kernel)
private theorem piece2624 : Between 2624 2656 :=
  between_checked 2624 32 (by decide +kernel)
private theorem piece2656 : Between 2656 2688 :=
  between_checked 2656 32 (by decide +kernel)
theorem grid020 : Between 2560 2688 := (join (join piece2560 piece2592) (join piece2624 piece2656))
end Normalized014
