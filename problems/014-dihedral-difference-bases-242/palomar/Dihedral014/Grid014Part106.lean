module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part104

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13568 : Between 13568 13600 :=
  between_checked 13568 32 (by decide +kernel)
private theorem piece13600 : Between 13600 13632 :=
  between_checked 13600 32 (by decide +kernel)
private theorem piece13632 : Between 13632 13664 :=
  between_checked 13632 32 (by decide +kernel)
private theorem piece13664 : Between 13664 13696 :=
  between_checked 13664 32 (by decide +kernel)
theorem grid106 : Between 13568 13696 := (join (join piece13568 piece13600) (join piece13632 piece13664))
end Normalized014
