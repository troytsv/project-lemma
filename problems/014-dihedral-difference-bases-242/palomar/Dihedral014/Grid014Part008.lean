module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part006

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1024 : Between 1024 1056 :=
  between_checked 1024 32 (by decide +kernel)
private theorem piece1056 : Between 1056 1088 :=
  between_checked 1056 32 (by decide +kernel)
private theorem piece1088 : Between 1088 1120 :=
  between_checked 1088 32 (by decide +kernel)
private theorem piece1120 : Between 1120 1152 :=
  between_checked 1120 32 (by decide +kernel)
theorem grid008 : Between 1024 1152 := (join (join piece1024 piece1056) (join piece1088 piece1120))
end Normalized014
