module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part038

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5120 : Between 5120 5152 :=
  between_checked 5120 32 (by decide +kernel)
private theorem piece5152 : Between 5152 5184 :=
  between_checked 5152 32 (by decide +kernel)
private theorem piece5184 : Between 5184 5216 :=
  between_checked 5184 32 (by decide +kernel)
private theorem piece5216 : Between 5216 5248 :=
  between_checked 5216 32 (by decide +kernel)
theorem grid040 : Between 5120 5248 := (join (join piece5120 piece5152) (join piece5184 piece5216))
end Normalized014
