module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part080

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10496 : Between 10496 10528 :=
  between_checked 10496 32 (by decide +kernel)
private theorem piece10528 : Between 10528 10560 :=
  between_checked 10528 32 (by decide +kernel)
private theorem piece10560 : Between 10560 10592 :=
  between_checked 10560 32 (by decide +kernel)
private theorem piece10592 : Between 10592 10624 :=
  between_checked 10592 32 (by decide +kernel)
theorem grid082 : Between 10496 10624 := (join (join piece10496 piece10528) (join piece10560 piece10592))
end Normalized014
