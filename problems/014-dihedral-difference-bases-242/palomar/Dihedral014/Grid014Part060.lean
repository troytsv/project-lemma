module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part058

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7680 : Between 7680 7712 :=
  between_checked 7680 32 (by decide +kernel)
private theorem piece7712 : Between 7712 7744 :=
  between_checked 7712 32 (by decide +kernel)
private theorem piece7744 : Between 7744 7776 :=
  between_checked 7744 32 (by decide +kernel)
private theorem piece7776 : Between 7776 7808 :=
  between_checked 7776 32 (by decide +kernel)
theorem grid060 : Between 7680 7808 := (join (join piece7680 piece7712) (join piece7744 piece7776))
end Normalized014
