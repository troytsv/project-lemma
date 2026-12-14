module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part033

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4480 : Between 4480 4512 :=
  between_checked 4480 32 (by decide +kernel)
private theorem piece4512 : Between 4512 4544 :=
  between_checked 4512 32 (by decide +kernel)
private theorem piece4544 : Between 4544 4576 :=
  between_checked 4544 32 (by decide +kernel)
private theorem piece4576 : Between 4576 4608 :=
  between_checked 4576 32 (by decide +kernel)
theorem grid035 : Between 4480 4608 := (join (join piece4480 piece4512) (join piece4544 piece4576))
end Normalized014
