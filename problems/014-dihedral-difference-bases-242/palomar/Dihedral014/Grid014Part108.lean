module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part106

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13824 : Between 13824 13856 :=
  between_checked 13824 32 (by decide +kernel)
private theorem piece13856 : Between 13856 13888 :=
  between_checked 13856 32 (by decide +kernel)
private theorem piece13888 : Between 13888 13920 :=
  between_checked 13888 32 (by decide +kernel)
private theorem piece13920 : Between 13920 13952 :=
  between_checked 13920 32 (by decide +kernel)
theorem grid108 : Between 13824 13952 := (join (join piece13824 piece13856) (join piece13888 piece13920))
end Normalized014
