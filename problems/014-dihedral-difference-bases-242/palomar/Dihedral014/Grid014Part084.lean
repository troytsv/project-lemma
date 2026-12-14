module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part082

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece10752 : Between 10752 10784 :=
  between_checked 10752 32 (by decide +kernel)
private theorem piece10784 : Between 10784 10816 :=
  between_checked 10784 32 (by decide +kernel)
private theorem piece10816 : Between 10816 10848 :=
  between_checked 10816 32 (by decide +kernel)
private theorem piece10848 : Between 10848 10880 :=
  between_checked 10848 32 (by decide +kernel)
theorem grid084 : Between 10752 10880 := (join (join piece10752 piece10784) (join piece10816 piece10848))
end Normalized014
