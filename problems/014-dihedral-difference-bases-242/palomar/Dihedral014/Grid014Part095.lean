module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part093

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece12160 : Between 12160 12192 :=
  between_checked 12160 32 (by decide +kernel)
private theorem piece12192 : Between 12192 12224 :=
  between_checked 12192 32 (by decide +kernel)
private theorem piece12224 : Between 12224 12256 :=
  between_checked 12224 32 (by decide +kernel)
private theorem piece12256 : Between 12256 12288 :=
  between_checked 12256 32 (by decide +kernel)
theorem grid095 : Between 12160 12288 := (join (join piece12160 piece12192) (join piece12224 piece12256))
end Normalized014
