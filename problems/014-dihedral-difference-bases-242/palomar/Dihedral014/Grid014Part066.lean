module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part064

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8448 : Between 8448 8480 :=
  between_checked 8448 32 (by decide +kernel)
private theorem piece8480 : Between 8480 8512 :=
  between_checked 8480 32 (by decide +kernel)
private theorem piece8512 : Between 8512 8544 :=
  between_checked 8512 32 (by decide +kernel)
private theorem piece8544 : Between 8544 8576 :=
  between_checked 8544 32 (by decide +kernel)
theorem grid066 : Between 8448 8576 := (join (join piece8448 piece8480) (join piece8512 piece8544))
end Normalized014
