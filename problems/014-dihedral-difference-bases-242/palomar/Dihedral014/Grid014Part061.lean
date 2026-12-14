module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part059

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece7808 : Between 7808 7840 :=
  between_checked 7808 32 (by decide +kernel)
private theorem piece7840 : Between 7840 7872 :=
  between_checked 7840 32 (by decide +kernel)
private theorem piece7872 : Between 7872 7904 :=
  between_checked 7872 32 (by decide +kernel)
private theorem piece7904 : Between 7904 7936 :=
  between_checked 7904 32 (by decide +kernel)
theorem grid061 : Between 7808 7936 := (join (join piece7808 piece7840) (join piece7872 piece7904))
end Normalized014
