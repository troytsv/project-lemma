module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part029

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3968 : Between 3968 4000 :=
  between_checked 3968 32 (by decide +kernel)
private theorem piece4000 : Between 4000 4032 :=
  between_checked 4000 32 (by decide +kernel)
private theorem piece4032 : Between 4032 4064 :=
  between_checked 4032 32 (by decide +kernel)
private theorem piece4064 : Between 4064 4096 :=
  between_checked 4064 32 (by decide +kernel)
theorem grid031 : Between 3968 4096 := (join (join piece3968 piece4000) (join piece4032 piece4064))
end Normalized014
