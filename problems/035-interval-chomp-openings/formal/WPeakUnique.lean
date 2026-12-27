import WPeakSlots
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}
set_option maxHeartbeats 9000000 in
theorem unique {d e : Ink} (s : Size a p n g)
    (u : Spot a p n g i d) (v : Spot a p n g k e) (r : i=k) :
    d.x=e.x := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  cases u <;> cases v <;> simp only <;> omega
#print axioms unique
end
end Current.Wide.Peak

