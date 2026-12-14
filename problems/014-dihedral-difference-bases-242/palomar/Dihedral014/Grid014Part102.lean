module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part100

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece13056 : Between 13056 13088 :=
  between_checked 13056 32 (by decide +kernel)
private theorem piece13088 : Between 13088 13120 :=
  between_checked 13088 32 (by decide +kernel)
private theorem piece13120 : Between 13120 13152 :=
  between_checked 13120 32 (by decide +kernel)
private theorem piece13152 : Between 13152 13184 :=
  between_checked 13152 32 (by decide +kernel)
theorem grid102 : Between 13056 13184 := (join (join piece13056 piece13088) (join piece13120 piece13152))
end Normalized014
