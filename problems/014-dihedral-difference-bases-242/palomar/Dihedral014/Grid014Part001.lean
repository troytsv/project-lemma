module

public import Dihedral014.GridInterval014

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece128 : Between 128 160 :=
  between_checked 128 32 (by decide +kernel)
private theorem piece160 : Between 160 192 :=
  between_checked 160 32 (by decide +kernel)
private theorem piece192 : Between 192 224 :=
  between_checked 192 32 (by decide +kernel)
private theorem piece224 : Between 224 256 :=
  between_checked 224 32 (by decide +kernel)
theorem grid001 : Between 128 256 := (join (join piece128 piece160) (join piece192 piece224))
end Normalized014
