module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part066

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8704 : Between 8704 8736 :=
  between_checked 8704 32 (by decide +kernel)
private theorem piece8736 : Between 8736 8768 :=
  between_checked 8736 32 (by decide +kernel)
private theorem piece8768 : Between 8768 8800 :=
  between_checked 8768 32 (by decide +kernel)
private theorem piece8800 : Between 8800 8832 :=
  between_checked 8800 32 (by decide +kernel)
theorem grid068 : Between 8704 8832 := (join (join piece8704 piece8736) (join piece8768 piece8800))
end Normalized014
