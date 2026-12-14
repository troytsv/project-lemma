module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part052

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6912 : Between 6912 6944 :=
  between_checked 6912 32 (by decide +kernel)
private theorem piece6944 : Between 6944 6976 :=
  between_checked 6944 32 (by decide +kernel)
private theorem piece6976 : Between 6976 7008 :=
  between_checked 6976 32 (by decide +kernel)
private theorem piece7008 : Between 7008 7040 :=
  between_checked 7008 32 (by decide +kernel)
theorem grid054 : Between 6912 7040 := (join (join piece6912 piece6944) (join piece6976 piece7008))
end Normalized014
