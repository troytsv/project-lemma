module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part007

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1152 : Between 1152 1184 :=
  between_checked 1152 32 (by decide +kernel)
private theorem piece1184 : Between 1184 1216 :=
  between_checked 1184 32 (by decide +kernel)
private theorem piece1216 : Between 1216 1248 :=
  between_checked 1216 32 (by decide +kernel)
private theorem piece1248 : Between 1248 1280 :=
  between_checked 1248 32 (by decide +kernel)
theorem grid009 : Between 1152 1280 := (join (join piece1152 piece1184) (join piece1216 piece1248))
end Normalized014
