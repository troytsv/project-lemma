module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part043

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5760 : Between 5760 5792 :=
  between_checked 5760 32 (by decide +kernel)
private theorem piece5792 : Between 5792 5824 :=
  between_checked 5792 32 (by decide +kernel)
private theorem piece5824 : Between 5824 5856 :=
  between_checked 5824 32 (by decide +kernel)
private theorem piece5856 : Between 5856 5888 :=
  between_checked 5856 32 (by decide +kernel)
theorem grid045 : Between 5760 5888 := (join (join piece5760 piece5792) (join piece5824 piece5856))
end Normalized014
