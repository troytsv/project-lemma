module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part076

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9984 : Between 9984 10016 :=
  between_checked 9984 32 (by decide +kernel)
private theorem piece10016 : Between 10016 10048 :=
  between_checked 10016 32 (by decide +kernel)
private theorem piece10048 : Between 10048 10080 :=
  between_checked 10048 32 (by decide +kernel)
private theorem piece10080 : Between 10080 10112 :=
  between_checked 10080 32 (by decide +kernel)
theorem grid078 : Between 9984 10112 := (join (join piece9984 piece10016) (join piece10048 piece10080))
end Normalized014
