module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part069

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9088 : Between 9088 9120 :=
  between_checked 9088 32 (by decide +kernel)
private theorem piece9120 : Between 9120 9152 :=
  between_checked 9120 32 (by decide +kernel)
private theorem piece9152 : Between 9152 9184 :=
  between_checked 9152 32 (by decide +kernel)
private theorem piece9184 : Between 9184 9216 :=
  between_checked 9184 32 (by decide +kernel)
theorem grid071 : Between 9088 9216 := (join (join piece9088 piece9120) (join piece9152 piece9184))
end Normalized014
