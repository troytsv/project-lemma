module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part072

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9472 : Between 9472 9504 :=
  between_checked 9472 32 (by decide +kernel)
private theorem piece9504 : Between 9504 9536 :=
  between_checked 9504 32 (by decide +kernel)
private theorem piece9536 : Between 9536 9568 :=
  between_checked 9536 32 (by decide +kernel)
private theorem piece9568 : Between 9568 9600 :=
  between_checked 9568 32 (by decide +kernel)
theorem grid074 : Between 9472 9600 := (join (join piece9472 piece9504) (join piece9536 piece9568))
end Normalized014
