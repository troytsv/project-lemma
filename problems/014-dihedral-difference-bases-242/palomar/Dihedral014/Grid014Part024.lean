module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part022

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3072 : Between 3072 3104 :=
  between_checked 3072 32 (by decide +kernel)
private theorem piece3104 : Between 3104 3136 :=
  between_checked 3104 32 (by decide +kernel)
private theorem piece3136 : Between 3136 3168 :=
  between_checked 3136 32 (by decide +kernel)
private theorem piece3168 : Between 3168 3200 :=
  between_checked 3168 32 (by decide +kernel)
theorem grid024 : Between 3072 3200 := (join (join piece3072 piece3104) (join piece3136 piece3168))
end Normalized014
