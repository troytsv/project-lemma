module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part110

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece14336 : Between 14336 14368 :=
  between_checked 14336 32 (by decide +kernel)
private theorem piece14368 : Between 14368 14400 :=
  between_checked 14368 32 (by decide +kernel)
private theorem piece14400 : Between 14400 14432 :=
  between_checked 14400 32 (by decide +kernel)
private theorem piece14432 : Between 14432 14464 :=
  between_checked 14432 32 (by decide +kernel)
theorem grid112 : Between 14336 14464 := (join (join piece14336 piece14368) (join piece14400 piece14432))
end Normalized014
