module

public import Dihedral014.GridInterval014

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece0 : Between 0 32 :=
  between_checked 0 32 (by decide +kernel)
private theorem piece32 : Between 32 64 :=
  between_checked 32 32 (by decide +kernel)
private theorem piece64 : Between 64 96 :=
  between_checked 64 32 (by decide +kernel)
private theorem piece96 : Between 96 128 :=
  between_checked 96 32 (by decide +kernel)
theorem grid000 : Between 0 128 := (join (join piece0 piece32) (join piece64 piece96))
end Normalized014
