module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part097

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12672 : Between 12672 12704 :=
  between_checked 12672 32 (by decide +kernel)
private theorem piece12704 : Between 12704 12736 :=
  between_checked 12704 32 (by decide +kernel)
private theorem piece12736 : Between 12736 12768 :=
  between_checked 12736 32 (by decide +kernel)
private theorem piece12768 : Between 12768 12800 :=
  between_checked 12768 32 (by decide +kernel)
theorem grid099 : Between 12672 12800 := (join (join piece12672 piece12704) (join piece12736 piece12768))
end Normalized014
