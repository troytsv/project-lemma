module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part016

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2304 : Between 2304 2336 :=
  between_checked 2304 32 (by decide +kernel)
private theorem piece2336 : Between 2336 2368 :=
  between_checked 2336 32 (by decide +kernel)
private theorem piece2368 : Between 2368 2400 :=
  between_checked 2368 32 (by decide +kernel)
private theorem piece2400 : Between 2400 2432 :=
  between_checked 2400 32 (by decide +kernel)
theorem grid018 : Between 2304 2432 := (join (join piece2304 piece2336) (join piece2368 piece2400))
end Normalized014
