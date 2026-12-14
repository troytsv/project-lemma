module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part021

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2944 : Between 2944 2976 :=
  between_checked 2944 32 (by decide +kernel)
private theorem piece2976 : Between 2976 3008 :=
  between_checked 2976 32 (by decide +kernel)
private theorem piece3008 : Between 3008 3040 :=
  between_checked 3008 32 (by decide +kernel)
private theorem piece3040 : Between 3040 3072 :=
  between_checked 3040 32 (by decide +kernel)
theorem grid023 : Between 2944 3072 := (join (join piece2944 piece2976) (join piece3008 piece3040))
end Normalized014
