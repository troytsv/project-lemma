module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part011

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1664 : Between 1664 1696 :=
  between_checked 1664 32 (by decide +kernel)
private theorem piece1696 : Between 1696 1728 :=
  between_checked 1696 32 (by decide +kernel)
private theorem piece1728 : Between 1728 1760 :=
  between_checked 1728 32 (by decide +kernel)
private theorem piece1760 : Between 1760 1792 :=
  between_checked 1760 32 (by decide +kernel)
theorem grid013 : Between 1664 1792 := (join (join piece1664 piece1696) (join piece1728 piece1760))
end Normalized014
