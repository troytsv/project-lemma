module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part036

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4864 : Between 4864 4896 :=
  between_checked 4864 32 (by decide +kernel)
private theorem piece4896 : Between 4896 4928 :=
  between_checked 4896 32 (by decide +kernel)
private theorem piece4928 : Between 4928 4960 :=
  between_checked 4928 32 (by decide +kernel)
private theorem piece4960 : Between 4960 4992 :=
  between_checked 4960 32 (by decide +kernel)
theorem grid038 : Between 4864 4992 := (join (join piece4864 piece4896) (join piece4928 piece4960))
end Normalized014
