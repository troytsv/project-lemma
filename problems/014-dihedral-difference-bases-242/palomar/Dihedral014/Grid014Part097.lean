module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part095

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12416 : Between 12416 12448 :=
  between_checked 12416 32 (by decide +kernel)
private theorem piece12448 : Between 12448 12480 :=
  between_checked 12448 32 (by decide +kernel)
private theorem piece12480 : Between 12480 12512 :=
  between_checked 12480 32 (by decide +kernel)
private theorem piece12512 : Between 12512 12544 :=
  between_checked 12512 32 (by decide +kernel)
theorem grid097 : Between 12416 12544 := (join (join piece12416 piece12448) (join piece12480 piece12512))
end Normalized014
