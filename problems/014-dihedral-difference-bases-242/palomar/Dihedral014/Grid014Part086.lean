module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part084

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11008 : Between 11008 11040 :=
  between_checked 11008 32 (by decide +kernel)
private theorem piece11040 : Between 11040 11072 :=
  between_checked 11040 32 (by decide +kernel)
private theorem piece11072 : Between 11072 11104 :=
  between_checked 11072 32 (by decide +kernel)
private theorem piece11104 : Between 11104 11136 :=
  between_checked 11104 32 (by decide +kernel)
theorem grid086 : Between 11008 11136 := (join (join piece11008 piece11040) (join piece11072 piece11104))
end Normalized014
