module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part020

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece2816 : Between 2816 2848 :=
  between_checked 2816 32 (by decide +kernel)
private theorem piece2848 : Between 2848 2880 :=
  between_checked 2848 32 (by decide +kernel)
private theorem piece2880 : Between 2880 2912 :=
  between_checked 2880 32 (by decide +kernel)
private theorem piece2912 : Between 2912 2944 :=
  between_checked 2912 32 (by decide +kernel)
theorem grid022 : Between 2816 2944 := (join (join piece2816 piece2848) (join piece2880 piece2912))
end Normalized014
