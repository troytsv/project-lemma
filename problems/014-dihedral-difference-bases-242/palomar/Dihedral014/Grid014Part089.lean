module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part087

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11392 : Between 11392 11424 :=
  between_checked 11392 32 (by decide +kernel)
private theorem piece11424 : Between 11424 11456 :=
  between_checked 11424 32 (by decide +kernel)
private theorem piece11456 : Between 11456 11488 :=
  between_checked 11456 32 (by decide +kernel)
private theorem piece11488 : Between 11488 11520 :=
  between_checked 11488 32 (by decide +kernel)
theorem grid089 : Between 11392 11520 := (join (join piece11392 piece11424) (join piece11456 piece11488))
end Normalized014
