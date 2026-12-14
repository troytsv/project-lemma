module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part075

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9856 : Between 9856 9888 :=
  between_checked 9856 32 (by decide +kernel)
private theorem piece9888 : Between 9888 9920 :=
  between_checked 9888 32 (by decide +kernel)
private theorem piece9920 : Between 9920 9952 :=
  between_checked 9920 32 (by decide +kernel)
private theorem piece9952 : Between 9952 9984 :=
  between_checked 9952 32 (by decide +kernel)
theorem grid077 : Between 9856 9984 := (join (join piece9856 piece9888) (join piece9920 piece9952))
end Normalized014
