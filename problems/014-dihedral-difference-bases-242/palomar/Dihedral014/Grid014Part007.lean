module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part005

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece896 : Between 896 928 :=
  between_checked 896 32 (by decide +kernel)
private theorem piece928 : Between 928 960 :=
  between_checked 928 32 (by decide +kernel)
private theorem piece960 : Between 960 992 :=
  between_checked 960 32 (by decide +kernel)
private theorem piece992 : Between 992 1024 :=
  between_checked 992 32 (by decide +kernel)
theorem grid007 : Between 896 1024 := (join (join piece896 piece928) (join piece960 piece992))
end Normalized014
