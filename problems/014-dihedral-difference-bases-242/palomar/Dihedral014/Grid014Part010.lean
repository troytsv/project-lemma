module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part008

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1280 : Between 1280 1312 :=
  between_checked 1280 32 (by decide +kernel)
private theorem piece1312 : Between 1312 1344 :=
  between_checked 1312 32 (by decide +kernel)
private theorem piece1344 : Between 1344 1376 :=
  between_checked 1344 32 (by decide +kernel)
private theorem piece1376 : Between 1376 1408 :=
  between_checked 1376 32 (by decide +kernel)
theorem grid010 : Between 1280 1408 := (join (join piece1280 piece1312) (join piece1344 piece1376))
end Normalized014
