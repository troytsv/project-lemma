module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part037

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4992 : Between 4992 5024 :=
  between_checked 4992 32 (by decide +kernel)
private theorem piece5024 : Between 5024 5056 :=
  between_checked 5024 32 (by decide +kernel)
private theorem piece5056 : Between 5056 5088 :=
  between_checked 5056 32 (by decide +kernel)
private theorem piece5088 : Between 5088 5120 :=
  between_checked 5088 32 (by decide +kernel)
theorem grid039 : Between 4992 5120 := (join (join piece4992 piece5024) (join piece5056 piece5088))
end Normalized014
