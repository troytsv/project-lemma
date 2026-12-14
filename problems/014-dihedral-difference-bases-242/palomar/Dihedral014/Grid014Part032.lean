module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part030

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4096 : Between 4096 4128 :=
  between_checked 4096 32 (by decide +kernel)
private theorem piece4128 : Between 4128 4160 :=
  between_checked 4128 32 (by decide +kernel)
private theorem piece4160 : Between 4160 4192 :=
  between_checked 4160 32 (by decide +kernel)
private theorem piece4192 : Between 4192 4224 :=
  between_checked 4192 32 (by decide +kernel)
theorem grid032 : Between 4096 4224 := (join (join piece4096 piece4128) (join piece4160 piece4192))
end Normalized014
