module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part098

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12800 : Between 12800 12832 :=
  between_checked 12800 32 (by decide +kernel)
private theorem piece12832 : Between 12832 12864 :=
  between_checked 12832 32 (by decide +kernel)
private theorem piece12864 : Between 12864 12896 :=
  between_checked 12864 32 (by decide +kernel)
private theorem piece12896 : Between 12896 12928 :=
  between_checked 12896 32 (by decide +kernel)
theorem grid100 : Between 12800 12928 := (join (join piece12800 piece12832) (join piece12864 piece12896))
end Normalized014
