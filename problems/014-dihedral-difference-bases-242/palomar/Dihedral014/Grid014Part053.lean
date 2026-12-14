module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part051

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6784 : Between 6784 6816 :=
  between_checked 6784 32 (by decide +kernel)
private theorem piece6816 : Between 6816 6848 :=
  between_checked 6816 32 (by decide +kernel)
private theorem piece6848 : Between 6848 6880 :=
  between_checked 6848 32 (by decide +kernel)
private theorem piece6880 : Between 6880 6912 :=
  between_checked 6880 32 (by decide +kernel)
theorem grid053 : Between 6784 6912 := (join (join piece6784 piece6816) (join piece6848 piece6880))
end Normalized014
