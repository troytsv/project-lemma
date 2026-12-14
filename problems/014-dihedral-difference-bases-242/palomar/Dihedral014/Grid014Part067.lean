module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part065

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8576 : Between 8576 8608 :=
  between_checked 8576 32 (by decide +kernel)
private theorem piece8608 : Between 8608 8640 :=
  between_checked 8608 32 (by decide +kernel)
private theorem piece8640 : Between 8640 8672 :=
  between_checked 8640 32 (by decide +kernel)
private theorem piece8672 : Between 8672 8704 :=
  between_checked 8672 32 (by decide +kernel)
theorem grid067 : Between 8576 8704 := (join (join piece8576 piece8608) (join piece8640 piece8672))
end Normalized014
