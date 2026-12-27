import NearLineMiddlePass
import NearLineFansDone

namespace Interval.Strand

theorem lower {a c : Nat} (s : Size a c) :
    Local a c off (Rim.first a c) (4*a-3) (field a c) (mark a) := by
  have f : NearRim.Size a c :=
    ⟨s.bound,s.line,s.even,by have := s.line;have := s.even;omega⟩
  exact NearPass.proved f (NearPass.Fans.closedCut f)

#check lower
#print axioms lower

end Interval.Strand
