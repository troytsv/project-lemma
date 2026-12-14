module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part112

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece14592 : Between 14592 14605 :=
  between_checked 14592 13 (by decide +kernel)
private theorem piece14605 : Between 14605 14617 :=
  between_checked 14605 12 (by decide +kernel)
private theorem piece14617 : Between 14617 14629 :=
  between_checked 14617 12 (by decide +kernel)
private theorem piece14629 : Between 14629 14641 :=
  between_checked 14629 12 (by decide +kernel)
theorem grid114 : Between 14592 14641 := (join (join piece14592 piece14605) (join piece14617 piece14629))
end Normalized014
