module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part073

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9600 : Between 9600 9632 :=
  between_checked 9600 32 (by decide +kernel)
private theorem piece9632 : Between 9632 9664 :=
  between_checked 9632 32 (by decide +kernel)
private theorem piece9664 : Between 9664 9696 :=
  between_checked 9664 32 (by decide +kernel)
private theorem piece9696 : Between 9696 9728 :=
  between_checked 9696 32 (by decide +kernel)
theorem grid075 : Between 9600 9728 := (join (join piece9600 piece9632) (join piece9664 piece9696))
end Normalized014
