import CCoveSlots
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

variable {d e : Ink}
set_option maxHeartbeats 16000000 in
theorem sorted (s : Size a p n g)
    (u : Spot a p n g t j i d) (v : Spot a p n g t j k e) (r : i<k) :
    compareAt (Interval.D a (p+4)) d e := by
  have := s.start;have := s.wide;have := s.left;have := s.upper
  cases u <;> cases v <;> first
    | exfalso;omega
    | simp [compareAt,Interval.D,Role.ahead,Role.back,tagY,tagH,tagZ,tagK,tagR,
        tagU,tagA,tagD,tagB,tagG,tagC,tagT,tagX,tagW,tagF,tagI,tagJ,Nat.testBit] <;>omega
#print axioms sorted
end
end Current.Cove
