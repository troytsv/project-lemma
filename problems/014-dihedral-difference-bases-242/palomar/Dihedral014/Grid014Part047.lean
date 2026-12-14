module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part045

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6016 : Between 6016 6048 :=
  between_checked 6016 32 (by decide +kernel)
private theorem piece6048 : Between 6048 6080 :=
  between_checked 6048 32 (by decide +kernel)
private theorem piece6080 : Between 6080 6112 :=
  between_checked 6080 32 (by decide +kernel)
private theorem piece6112 : Between 6112 6144 :=
  between_checked 6112 32 (by decide +kernel)
theorem grid047 : Between 6016 6144 := (join (join piece6016 piece6048) (join piece6080 piece6112))
end Normalized014
