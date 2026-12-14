module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part000

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece256 : Between 256 288 :=
  between_checked 256 32 (by decide +kernel)
private theorem piece288 : Between 288 320 :=
  between_checked 288 32 (by decide +kernel)
private theorem piece320 : Between 320 352 :=
  between_checked 320 32 (by decide +kernel)
private theorem piece352 : Between 352 384 :=
  between_checked 352 32 (by decide +kernel)
theorem grid002 : Between 256 384 := (join (join piece256 piece288) (join piece320 piece352))
end Normalized014
