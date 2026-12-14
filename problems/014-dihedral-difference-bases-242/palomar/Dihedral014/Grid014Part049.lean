module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part047

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece6272 : Between 6272 6304 :=
  between_checked 6272 32 (by decide +kernel)
private theorem piece6304 : Between 6304 6336 :=
  between_checked 6304 32 (by decide +kernel)
private theorem piece6336 : Between 6336 6368 :=
  between_checked 6336 32 (by decide +kernel)
private theorem piece6368 : Between 6368 6400 :=
  between_checked 6368 32 (by decide +kernel)
theorem grid049 : Between 6272 6400 := (join (join piece6272 piece6304) (join piece6336 piece6368))
end Normalized014
