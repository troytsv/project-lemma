module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part086

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11264 : Between 11264 11296 :=
  between_checked 11264 32 (by decide +kernel)
private theorem piece11296 : Between 11296 11328 :=
  between_checked 11296 32 (by decide +kernel)
private theorem piece11328 : Between 11328 11360 :=
  between_checked 11328 32 (by decide +kernel)
private theorem piece11360 : Between 11360 11392 :=
  between_checked 11360 32 (by decide +kernel)
theorem grid088 : Between 11264 11392 := (join (join piece11264 piece11296) (join piece11328 piece11360))
end Normalized014
