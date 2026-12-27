import TinyEightSolve
import TinyEightHeadRule
import TinyEightHeadMark

namespace Interval.Eight.Cube.Head
variable {a m : Nat} {P : Board}

theorem terminal (lo:31≤a) (cap:Roof a P) (v:View a P m) :
    Loss a 8 (Interval.Eight.Head.trigger a) P ↔ accepts (west a P) (east a P) m := by
  refine solve lo (w:=a-15) (by omega) (by omega) accepts ?_ cap v
  intro Q n view
  rw [←mark_ok lo view]
  exact unfoldGame view.small _ _

#print axioms terminal
end Interval.Eight.Cube.Head
