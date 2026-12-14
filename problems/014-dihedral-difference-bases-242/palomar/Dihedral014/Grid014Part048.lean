module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part046

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6144 : Between 6144 6176 :=
  between_checked 6144 32 (by decide +kernel)
private theorem piece6176 : Between 6176 6208 :=
  between_checked 6176 32 (by decide +kernel)
private theorem piece6208 : Between 6208 6240 :=
  between_checked 6208 32 (by decide +kernel)
private theorem piece6240 : Between 6240 6272 :=
  between_checked 6240 32 (by decide +kernel)
theorem grid048 : Between 6144 6272 := (join (join piece6144 piece6176) (join piece6208 piece6240))
end Normalized014
