module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part014

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2048 : Between 2048 2080 :=
  between_checked 2048 32 (by decide +kernel)
private theorem piece2080 : Between 2080 2112 :=
  between_checked 2080 32 (by decide +kernel)
private theorem piece2112 : Between 2112 2144 :=
  between_checked 2112 32 (by decide +kernel)
private theorem piece2144 : Between 2144 2176 :=
  between_checked 2144 32 (by decide +kernel)
theorem grid016 : Between 2048 2176 := (join (join piece2048 piece2080) (join piece2112 piece2144))
end Normalized014
