module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part001

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece384 : Between 384 416 :=
  between_checked 384 32 (by decide +kernel)
private theorem piece416 : Between 416 448 :=
  between_checked 416 32 (by decide +kernel)
private theorem piece448 : Between 448 480 :=
  between_checked 448 32 (by decide +kernel)
private theorem piece480 : Between 480 512 :=
  between_checked 480 32 (by decide +kernel)
theorem grid003 : Between 384 512 := (join (join piece384 piece416) (join piece448 piece480))
end Normalized014
