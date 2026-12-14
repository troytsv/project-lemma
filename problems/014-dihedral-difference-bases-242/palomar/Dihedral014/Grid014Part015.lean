module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part013

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece1920 : Between 1920 1952 :=
  between_checked 1920 32 (by decide +kernel)
private theorem piece1952 : Between 1952 1984 :=
  between_checked 1952 32 (by decide +kernel)
private theorem piece1984 : Between 1984 2016 :=
  between_checked 1984 32 (by decide +kernel)
private theorem piece2016 : Between 2016 2048 :=
  between_checked 2016 32 (by decide +kernel)
theorem grid015 : Between 1920 2048 := (join (join piece1920 piece1952) (join piece1984 piece2016))
end Normalized014
