module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part062

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8192 : Between 8192 8224 :=
  between_checked 8192 32 (by decide +kernel)
private theorem piece8224 : Between 8224 8256 :=
  between_checked 8224 32 (by decide +kernel)
private theorem piece8256 : Between 8256 8288 :=
  between_checked 8256 32 (by decide +kernel)
private theorem piece8288 : Between 8288 8320 :=
  between_checked 8288 32 (by decide +kernel)
theorem grid064 : Between 8192 8320 := (join (join piece8192 piece8224) (join piece8256 piece8288))
end Normalized014
