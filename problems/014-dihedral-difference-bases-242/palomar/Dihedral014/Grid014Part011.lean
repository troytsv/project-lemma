module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part009

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1408 : Between 1408 1440 :=
  between_checked 1408 32 (by decide +kernel)
private theorem piece1440 : Between 1440 1472 :=
  between_checked 1440 32 (by decide +kernel)
private theorem piece1472 : Between 1472 1504 :=
  between_checked 1472 32 (by decide +kernel)
private theorem piece1504 : Between 1504 1536 :=
  between_checked 1504 32 (by decide +kernel)
theorem grid011 : Between 1408 1536 := (join (join piece1408 piece1440) (join piece1472 piece1504))
end Normalized014
