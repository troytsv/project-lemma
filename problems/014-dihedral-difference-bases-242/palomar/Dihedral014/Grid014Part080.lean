module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part078

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10240 : Between 10240 10272 :=
  between_checked 10240 32 (by decide +kernel)
private theorem piece10272 : Between 10272 10304 :=
  between_checked 10272 32 (by decide +kernel)
private theorem piece10304 : Between 10304 10336 :=
  between_checked 10304 32 (by decide +kernel)
private theorem piece10336 : Between 10336 10368 :=
  between_checked 10336 32 (by decide +kernel)
theorem grid080 : Between 10240 10368 := (join (join piece10240 piece10272) (join piece10304 piece10336))
end Normalized014
