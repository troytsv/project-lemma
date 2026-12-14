module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part085

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11136 : Between 11136 11168 :=
  between_checked 11136 32 (by decide +kernel)
private theorem piece11168 : Between 11168 11200 :=
  between_checked 11168 32 (by decide +kernel)
private theorem piece11200 : Between 11200 11232 :=
  between_checked 11200 32 (by decide +kernel)
private theorem piece11232 : Between 11232 11264 :=
  between_checked 11232 32 (by decide +kernel)
theorem grid087 : Between 11136 11264 := (join (join piece11136 piece11168) (join piece11200 piece11232))
end Normalized014
