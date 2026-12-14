module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part099

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12928 : Between 12928 12960 :=
  between_checked 12928 32 (by decide +kernel)
private theorem piece12960 : Between 12960 12992 :=
  between_checked 12960 32 (by decide +kernel)
private theorem piece12992 : Between 12992 13024 :=
  between_checked 12992 32 (by decide +kernel)
private theorem piece13024 : Between 13024 13056 :=
  between_checked 13024 32 (by decide +kernel)
theorem grid101 : Between 12928 13056 := (join (join piece12928 piece12960) (join piece12992 piece13024))
end Normalized014
