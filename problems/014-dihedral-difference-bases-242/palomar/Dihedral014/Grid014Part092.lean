module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part090

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11776 : Between 11776 11808 :=
  between_checked 11776 32 (by decide +kernel)
private theorem piece11808 : Between 11808 11840 :=
  between_checked 11808 32 (by decide +kernel)
private theorem piece11840 : Between 11840 11872 :=
  between_checked 11840 32 (by decide +kernel)
private theorem piece11872 : Between 11872 11904 :=
  between_checked 11872 32 (by decide +kernel)
theorem grid092 : Between 11776 11904 := (join (join piece11776 piece11808) (join piece11840 piece11872))
end Normalized014
