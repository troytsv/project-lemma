module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part035

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece4736 : Between 4736 4768 :=
  between_checked 4736 32 (by decide +kernel)
private theorem piece4768 : Between 4768 4800 :=
  between_checked 4768 32 (by decide +kernel)
private theorem piece4800 : Between 4800 4832 :=
  between_checked 4800 32 (by decide +kernel)
private theorem piece4832 : Between 4832 4864 :=
  between_checked 4832 32 (by decide +kernel)
theorem grid037 : Between 4736 4864 := (join (join piece4736 piece4768) (join piece4800 piece4832))
end Normalized014
