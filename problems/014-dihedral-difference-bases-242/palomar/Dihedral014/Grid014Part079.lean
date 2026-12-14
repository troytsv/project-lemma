module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part077

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10112 : Between 10112 10144 :=
  between_checked 10112 32 (by decide +kernel)
private theorem piece10144 : Between 10144 10176 :=
  between_checked 10144 32 (by decide +kernel)
private theorem piece10176 : Between 10176 10208 :=
  between_checked 10176 32 (by decide +kernel)
private theorem piece10208 : Between 10208 10240 :=
  between_checked 10208 32 (by decide +kernel)
theorem grid079 : Between 10112 10240 := (join (join piece10112 piece10144) (join piece10176 piece10208))
end Normalized014
