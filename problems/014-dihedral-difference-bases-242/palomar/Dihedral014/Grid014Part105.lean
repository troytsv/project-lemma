module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part103

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13440 : Between 13440 13472 :=
  between_checked 13440 32 (by decide +kernel)
private theorem piece13472 : Between 13472 13504 :=
  between_checked 13472 32 (by decide +kernel)
private theorem piece13504 : Between 13504 13536 :=
  between_checked 13504 32 (by decide +kernel)
private theorem piece13536 : Between 13536 13568 :=
  between_checked 13536 32 (by decide +kernel)
theorem grid105 : Between 13440 13568 := (join (join piece13440 piece13472) (join piece13504 piece13536))
end Normalized014
