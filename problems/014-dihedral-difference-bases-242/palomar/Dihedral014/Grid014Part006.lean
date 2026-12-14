module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part004

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece768 : Between 768 800 :=
  between_checked 768 32 (by decide +kernel)
private theorem piece800 : Between 800 832 :=
  between_checked 800 32 (by decide +kernel)
private theorem piece832 : Between 832 864 :=
  between_checked 832 32 (by decide +kernel)
private theorem piece864 : Between 864 896 :=
  between_checked 864 32 (by decide +kernel)
theorem grid006 : Between 768 896 := (join (join piece768 piece800) (join piece832 piece864))
end Normalized014
