module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part083

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10880 : Between 10880 10912 :=
  between_checked 10880 32 (by decide +kernel)
private theorem piece10912 : Between 10912 10944 :=
  between_checked 10912 32 (by decide +kernel)
private theorem piece10944 : Between 10944 10976 :=
  between_checked 10944 32 (by decide +kernel)
private theorem piece10976 : Between 10976 11008 :=
  between_checked 10976 32 (by decide +kernel)
theorem grid085 : Between 10880 11008 := (join (join piece10880 piece10912) (join piece10944 piece10976))
end Normalized014
