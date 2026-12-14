module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part061

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8064 : Between 8064 8096 :=
  between_checked 8064 32 (by decide +kernel)
private theorem piece8096 : Between 8096 8128 :=
  between_checked 8096 32 (by decide +kernel)
private theorem piece8128 : Between 8128 8160 :=
  between_checked 8128 32 (by decide +kernel)
private theorem piece8160 : Between 8160 8192 :=
  between_checked 8160 32 (by decide +kernel)
theorem grid063 : Between 8064 8192 := (join (join piece8064 piece8096) (join piece8128 piece8160))
end Normalized014
