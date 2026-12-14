module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part044

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5888 : Between 5888 5920 :=
  between_checked 5888 32 (by decide +kernel)
private theorem piece5920 : Between 5920 5952 :=
  between_checked 5920 32 (by decide +kernel)
private theorem piece5952 : Between 5952 5984 :=
  between_checked 5952 32 (by decide +kernel)
private theorem piece5984 : Between 5984 6016 :=
  between_checked 5984 32 (by decide +kernel)
theorem grid046 : Between 5888 6016 := (join (join piece5888 piece5920) (join piece5952 piece5984))
end Normalized014
