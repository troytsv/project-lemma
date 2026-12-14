module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part048

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6400 : Between 6400 6432 :=
  between_checked 6400 32 (by decide +kernel)
private theorem piece6432 : Between 6432 6464 :=
  between_checked 6432 32 (by decide +kernel)
private theorem piece6464 : Between 6464 6496 :=
  between_checked 6464 32 (by decide +kernel)
private theorem piece6496 : Between 6496 6528 :=
  between_checked 6496 32 (by decide +kernel)
theorem grid050 : Between 6400 6528 := (join (join piece6400 piece6432) (join piece6464 piece6496))
end Normalized014
