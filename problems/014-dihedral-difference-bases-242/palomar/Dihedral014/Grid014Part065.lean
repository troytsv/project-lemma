module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part063

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8320 : Between 8320 8352 :=
  between_checked 8320 32 (by decide +kernel)
private theorem piece8352 : Between 8352 8384 :=
  between_checked 8352 32 (by decide +kernel)
private theorem piece8384 : Between 8384 8416 :=
  between_checked 8384 32 (by decide +kernel)
private theorem piece8416 : Between 8416 8448 :=
  between_checked 8416 32 (by decide +kernel)
theorem grid065 : Between 8320 8448 := (join (join piece8320 piece8352) (join piece8384 piece8416))
end Normalized014
