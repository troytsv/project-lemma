module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part089

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11648 : Between 11648 11680 :=
  between_checked 11648 32 (by decide +kernel)
private theorem piece11680 : Between 11680 11712 :=
  between_checked 11680 32 (by decide +kernel)
private theorem piece11712 : Between 11712 11744 :=
  between_checked 11712 32 (by decide +kernel)
private theorem piece11744 : Between 11744 11776 :=
  between_checked 11744 32 (by decide +kernel)
theorem grid091 : Between 11648 11776 := (join (join piece11648 piece11680) (join piece11712 piece11744))
end Normalized014
