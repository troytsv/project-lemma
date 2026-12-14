module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part012

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1792 : Between 1792 1824 :=
  between_checked 1792 32 (by decide +kernel)
private theorem piece1824 : Between 1824 1856 :=
  between_checked 1824 32 (by decide +kernel)
private theorem piece1856 : Between 1856 1888 :=
  between_checked 1856 32 (by decide +kernel)
private theorem piece1888 : Between 1888 1920 :=
  between_checked 1888 32 (by decide +kernel)
theorem grid014 : Between 1792 1920 := (join (join piece1792 piece1824) (join piece1856 piece1888))
end Normalized014
