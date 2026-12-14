module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part042

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece5632 : Between 5632 5664 :=
  between_checked 5632 32 (by decide +kernel)
private theorem piece5664 : Between 5664 5696 :=
  between_checked 5664 32 (by decide +kernel)
private theorem piece5696 : Between 5696 5728 :=
  between_checked 5696 32 (by decide +kernel)
private theorem piece5728 : Between 5728 5760 :=
  between_checked 5728 32 (by decide +kernel)
theorem grid044 : Between 5632 5760 := (join (join piece5632 piece5664) (join piece5696 piece5728))
end Normalized014
