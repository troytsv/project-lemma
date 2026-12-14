module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part040

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5376 : Between 5376 5408 :=
  between_checked 5376 32 (by decide +kernel)
private theorem piece5408 : Between 5408 5440 :=
  between_checked 5408 32 (by decide +kernel)
private theorem piece5440 : Between 5440 5472 :=
  between_checked 5440 32 (by decide +kernel)
private theorem piece5472 : Between 5472 5504 :=
  between_checked 5472 32 (by decide +kernel)
theorem grid042 : Between 5376 5504 := (join (join piece5376 piece5408) (join piece5440 piece5472))
end Normalized014
