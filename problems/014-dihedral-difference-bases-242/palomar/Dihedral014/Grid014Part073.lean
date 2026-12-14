module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part071

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece9344 : Between 9344 9376 :=
  between_checked 9344 32 (by decide +kernel)
private theorem piece9376 : Between 9376 9408 :=
  between_checked 9376 32 (by decide +kernel)
private theorem piece9408 : Between 9408 9440 :=
  between_checked 9408 32 (by decide +kernel)
private theorem piece9440 : Between 9440 9472 :=
  between_checked 9440 32 (by decide +kernel)
theorem grid073 : Between 9344 9472 := (join (join piece9344 piece9376) (join piece9408 piece9440))
end Normalized014
