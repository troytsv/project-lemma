import WBayTape
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

set_option maxHeartbeats 13000000 in
theorem unique {d e : Ink} (s : Size a p n g)
    (f : Spot a p n g u i d) (v : Spot a p n g u k e) (r : i=k) :
    d.x=e.x := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  cases f <;> cases v <;> simp only <;> omega
#print axioms unique
end
end Current.Wide.Bay

