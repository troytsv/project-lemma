module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part079

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10368 : Between 10368 10400 :=
  between_checked 10368 32 (by decide +kernel)
private theorem piece10400 : Between 10400 10432 :=
  between_checked 10400 32 (by decide +kernel)
private theorem piece10432 : Between 10432 10464 :=
  between_checked 10432 32 (by decide +kernel)
private theorem piece10464 : Between 10464 10496 :=
  between_checked 10464 32 (by decide +kernel)
theorem grid081 : Between 10368 10496 := (join (join piece10368 piece10400) (join piece10432 piece10464))
end Normalized014
