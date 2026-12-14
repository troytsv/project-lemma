module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part041

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5504 : Between 5504 5536 :=
  between_checked 5504 32 (by decide +kernel)
private theorem piece5536 : Between 5536 5568 :=
  between_checked 5536 32 (by decide +kernel)
private theorem piece5568 : Between 5568 5600 :=
  between_checked 5568 32 (by decide +kernel)
private theorem piece5600 : Between 5600 5632 :=
  between_checked 5600 32 (by decide +kernel)
theorem grid043 : Between 5504 5632 := (join (join piece5504 piece5536) (join piece5568 piece5600))
end Normalized014
