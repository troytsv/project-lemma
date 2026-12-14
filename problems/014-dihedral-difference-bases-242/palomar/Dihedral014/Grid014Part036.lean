module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part034

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4608 : Between 4608 4640 :=
  between_checked 4608 32 (by decide +kernel)
private theorem piece4640 : Between 4640 4672 :=
  between_checked 4640 32 (by decide +kernel)
private theorem piece4672 : Between 4672 4704 :=
  between_checked 4672 32 (by decide +kernel)
private theorem piece4704 : Between 4704 4736 :=
  between_checked 4704 32 (by decide +kernel)
theorem grid036 : Between 4608 4736 := (join (join piece4608 piece4640) (join piece4672 piece4704))
end Normalized014
