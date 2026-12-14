module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part105

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13696 : Between 13696 13728 :=
  between_checked 13696 32 (by decide +kernel)
private theorem piece13728 : Between 13728 13760 :=
  between_checked 13728 32 (by decide +kernel)
private theorem piece13760 : Between 13760 13792 :=
  between_checked 13760 32 (by decide +kernel)
private theorem piece13792 : Between 13792 13824 :=
  between_checked 13792 32 (by decide +kernel)
theorem grid107 : Between 13696 13824 := (join (join piece13696 piece13728) (join piece13760 piece13792))
end Normalized014
