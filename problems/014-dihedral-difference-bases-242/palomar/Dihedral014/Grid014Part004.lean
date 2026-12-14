module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part002

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece512 : Between 512 544 :=
  between_checked 512 32 (by decide +kernel)
private theorem piece544 : Between 544 576 :=
  between_checked 544 32 (by decide +kernel)
private theorem piece576 : Between 576 608 :=
  between_checked 576 32 (by decide +kernel)
private theorem piece608 : Between 608 640 :=
  between_checked 608 32 (by decide +kernel)
theorem grid004 : Between 512 640 := (join (join piece512 piece544) (join piece576 piece608))
end Normalized014
