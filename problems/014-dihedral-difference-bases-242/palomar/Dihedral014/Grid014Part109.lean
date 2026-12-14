module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part107

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13952 : Between 13952 13984 :=
  between_checked 13952 32 (by decide +kernel)
private theorem piece13984 : Between 13984 14016 :=
  between_checked 13984 32 (by decide +kernel)
private theorem piece14016 : Between 14016 14048 :=
  between_checked 14016 32 (by decide +kernel)
private theorem piece14048 : Between 14048 14080 :=
  between_checked 14048 32 (by decide +kernel)
theorem grid109 : Between 13952 14080 := (join (join piece13952 piece13984) (join piece14016 piece14048))
end Normalized014
