module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part003

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece640 : Between 640 672 :=
  between_checked 640 32 (by decide +kernel)
private theorem piece672 : Between 672 704 :=
  between_checked 672 32 (by decide +kernel)
private theorem piece704 : Between 704 736 :=
  between_checked 704 32 (by decide +kernel)
private theorem piece736 : Between 736 768 :=
  between_checked 736 32 (by decide +kernel)
theorem grid005 : Between 640 768 := (join (join piece640 piece672) (join piece704 piece736))
end Normalized014
