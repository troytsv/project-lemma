module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part108

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece14080 : Between 14080 14112 :=
  between_checked 14080 32 (by decide +kernel)
private theorem piece14112 : Between 14112 14144 :=
  between_checked 14112 32 (by decide +kernel)
private theorem piece14144 : Between 14144 14176 :=
  between_checked 14144 32 (by decide +kernel)
private theorem piece14176 : Between 14176 14208 :=
  between_checked 14176 32 (by decide +kernel)
theorem grid110 : Between 14080 14208 := (join (join piece14080 piece14112) (join piece14144 piece14176))
end Normalized014
