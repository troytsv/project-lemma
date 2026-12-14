module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part088

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11520 : Between 11520 11552 :=
  between_checked 11520 32 (by decide +kernel)
private theorem piece11552 : Between 11552 11584 :=
  between_checked 11552 32 (by decide +kernel)
private theorem piece11584 : Between 11584 11616 :=
  between_checked 11584 32 (by decide +kernel)
private theorem piece11616 : Between 11616 11648 :=
  between_checked 11616 32 (by decide +kernel)
theorem grid090 : Between 11520 11648 := (join (join piece11520 piece11552) (join piece11584 piece11616))
end Normalized014
