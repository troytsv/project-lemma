module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part094

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12288 : Between 12288 12320 :=
  between_checked 12288 32 (by decide +kernel)
private theorem piece12320 : Between 12320 12352 :=
  between_checked 12320 32 (by decide +kernel)
private theorem piece12352 : Between 12352 12384 :=
  between_checked 12352 32 (by decide +kernel)
private theorem piece12384 : Between 12384 12416 :=
  between_checked 12384 32 (by decide +kernel)
theorem grid096 : Between 12288 12416 := (join (join piece12288 piece12320) (join piece12352 piece12384))
end Normalized014
