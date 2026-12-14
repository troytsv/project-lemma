module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part060

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7936 : Between 7936 7968 :=
  between_checked 7936 32 (by decide +kernel)
private theorem piece7968 : Between 7968 8000 :=
  between_checked 7968 32 (by decide +kernel)
private theorem piece8000 : Between 8000 8032 :=
  between_checked 8000 32 (by decide +kernel)
private theorem piece8032 : Between 8032 8064 :=
  between_checked 8032 32 (by decide +kernel)
theorem grid062 : Between 7936 8064 := (join (join piece7936 piece7968) (join piece8000 piece8032))
end Normalized014
