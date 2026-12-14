module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part039

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5248 : Between 5248 5280 :=
  between_checked 5248 32 (by decide +kernel)
private theorem piece5280 : Between 5280 5312 :=
  between_checked 5280 32 (by decide +kernel)
private theorem piece5312 : Between 5312 5344 :=
  between_checked 5312 32 (by decide +kernel)
private theorem piece5344 : Between 5344 5376 :=
  between_checked 5344 32 (by decide +kernel)
theorem grid041 : Between 5248 5376 := (join (join piece5248 piece5280) (join piece5312 piece5344))
end Normalized014
