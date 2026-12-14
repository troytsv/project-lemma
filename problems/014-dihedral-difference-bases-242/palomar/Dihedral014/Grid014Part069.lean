module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part067

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece8832 : Between 8832 8864 :=
  between_checked 8832 32 (by decide +kernel)
private theorem piece8864 : Between 8864 8896 :=
  between_checked 8864 32 (by decide +kernel)
private theorem piece8896 : Between 8896 8928 :=
  between_checked 8896 32 (by decide +kernel)
private theorem piece8928 : Between 8928 8960 :=
  between_checked 8928 32 (by decide +kernel)
theorem grid069 : Between 8832 8960 := (join (join piece8832 piece8864) (join piece8896 piece8928))
end Normalized014
