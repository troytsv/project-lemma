module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part019

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2688 : Between 2688 2720 :=
  between_checked 2688 32 (by decide +kernel)
private theorem piece2720 : Between 2720 2752 :=
  between_checked 2720 32 (by decide +kernel)
private theorem piece2752 : Between 2752 2784 :=
  between_checked 2752 32 (by decide +kernel)
private theorem piece2784 : Between 2784 2816 :=
  between_checked 2784 32 (by decide +kernel)
theorem grid021 : Between 2688 2816 := (join (join piece2688 piece2720) (join piece2752 piece2784))
end Normalized014
