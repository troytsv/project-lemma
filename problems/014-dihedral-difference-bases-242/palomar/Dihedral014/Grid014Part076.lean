module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part074

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9728 : Between 9728 9760 :=
  between_checked 9728 32 (by decide +kernel)
private theorem piece9760 : Between 9760 9792 :=
  between_checked 9760 32 (by decide +kernel)
private theorem piece9792 : Between 9792 9824 :=
  between_checked 9792 32 (by decide +kernel)
private theorem piece9824 : Between 9824 9856 :=
  between_checked 9824 32 (by decide +kernel)
theorem grid076 : Between 9728 9856 := (join (join piece9728 piece9760) (join piece9792 piece9824))
end Normalized014
