module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part028

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece3840 : Between 3840 3872 :=
  between_checked 3840 32 (by decide +kernel)
private theorem piece3872 : Between 3872 3904 :=
  between_checked 3872 32 (by decide +kernel)
private theorem piece3904 : Between 3904 3936 :=
  between_checked 3904 32 (by decide +kernel)
private theorem piece3936 : Between 3936 3968 :=
  between_checked 3936 32 (by decide +kernel)
theorem grid030 : Between 3840 3968 := (join (join piece3840 piece3872) (join piece3904 piece3936))
end Normalized014
