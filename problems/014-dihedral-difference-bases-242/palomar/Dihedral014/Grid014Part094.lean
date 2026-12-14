module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part092

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12032 : Between 12032 12064 :=
  between_checked 12032 32 (by decide +kernel)
private theorem piece12064 : Between 12064 12096 :=
  between_checked 12064 32 (by decide +kernel)
private theorem piece12096 : Between 12096 12128 :=
  between_checked 12096 32 (by decide +kernel)
private theorem piece12128 : Between 12128 12160 :=
  between_checked 12128 32 (by decide +kernel)
theorem grid094 : Between 12032 12160 := (join (join piece12032 piece12064) (join piece12096 piece12128))
end Normalized014
