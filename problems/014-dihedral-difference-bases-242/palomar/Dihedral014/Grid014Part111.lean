module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part109

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece14208 : Between 14208 14240 :=
  between_checked 14208 32 (by decide +kernel)
private theorem piece14240 : Between 14240 14272 :=
  between_checked 14240 32 (by decide +kernel)
private theorem piece14272 : Between 14272 14304 :=
  between_checked 14272 32 (by decide +kernel)
private theorem piece14304 : Between 14304 14336 :=
  between_checked 14304 32 (by decide +kernel)
theorem grid111 : Between 14208 14336 := (join (join piece14208 piece14240) (join piece14272 piece14304))
end Normalized014
