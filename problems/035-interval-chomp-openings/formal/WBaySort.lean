import WBayTape
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

set_option maxHeartbeats 19000000 in
theorem sorted {d e : Ink} (s : Size a p n g)
    (f : Spot a p n g u i d) (v : Spot a p n g u k e) (r : i<k) :
    compareAt (small a p n) d e := by
  have := s.low;have := s.wide;have := s.left;have := s.right
  cases f <;> cases v <;> first
    | exfalso;omega
    | simp [compareAt,small,row,Interval.D,Role.ahead,Role.back,tagA,tagB,tagC,tagR,tagU,tagY,tagT,
           tagH,tagI,tagJ,tagD,tagG,tagK,tagW,tagE,tagF,Nat.testBit] <;>omega
#print axioms sorted
end
end Current.Wide.Bay

