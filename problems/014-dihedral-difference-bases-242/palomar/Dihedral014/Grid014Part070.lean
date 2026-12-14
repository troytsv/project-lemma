module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part068

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8960 : Between 8960 8992 :=
  between_checked 8960 32 (by decide +kernel)
private theorem piece8992 : Between 8992 9024 :=
  between_checked 8992 32 (by decide +kernel)
private theorem piece9024 : Between 9024 9056 :=
  between_checked 9024 32 (by decide +kernel)
private theorem piece9056 : Between 9056 9088 :=
  between_checked 9056 32 (by decide +kernel)
theorem grid070 : Between 8960 9088 := (join (join piece8960 piece8992) (join piece9024 piece9056))
end Normalized014
