module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part010

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1536 : Between 1536 1568 :=
  between_checked 1536 32 (by decide +kernel)
private theorem piece1568 : Between 1568 1600 :=
  between_checked 1568 32 (by decide +kernel)
private theorem piece1600 : Between 1600 1632 :=
  between_checked 1600 32 (by decide +kernel)
private theorem piece1632 : Between 1632 1664 :=
  between_checked 1632 32 (by decide +kernel)
theorem grid012 : Between 1536 1664 := (join (join piece1536 piece1568) (join piece1600 piece1632))
end Normalized014
