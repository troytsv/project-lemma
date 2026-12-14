module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part050

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6656 : Between 6656 6688 :=
  between_checked 6656 32 (by decide +kernel)
private theorem piece6688 : Between 6688 6720 :=
  between_checked 6688 32 (by decide +kernel)
private theorem piece6720 : Between 6720 6752 :=
  between_checked 6720 32 (by decide +kernel)
private theorem piece6752 : Between 6752 6784 :=
  between_checked 6752 32 (by decide +kernel)
theorem grid052 : Between 6656 6784 := (join (join piece6656 piece6688) (join piece6720 piece6752))
end Normalized014
