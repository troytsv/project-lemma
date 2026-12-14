module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part101

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13184 : Between 13184 13216 :=
  between_checked 13184 32 (by decide +kernel)
private theorem piece13216 : Between 13216 13248 :=
  between_checked 13216 32 (by decide +kernel)
private theorem piece13248 : Between 13248 13280 :=
  between_checked 13248 32 (by decide +kernel)
private theorem piece13280 : Between 13280 13312 :=
  between_checked 13280 32 (by decide +kernel)
theorem grid103 : Between 13184 13312 := (join (join piece13184 piece13216) (join piece13248 piece13280))
end Normalized014
