import UpperPassLaw
import FanPassAll

namespace UpperPass

theorem frame {a c : Nat} (s : Rim.Size a c) : Frame a c (a-c-3) (c-1) := by
  have := s.width
  have := s.offset
  exact ⟨s,by omega,by omega⟩

theorem proved {a c : Nat} (s : Rim.Size a c) :
    Interval.Local a c (Rim.fan a) (Rim.second a c) (3*a-c-2) (Rim.initial a c) (Rim.mark a c) :=
  law (frame s) (Rim.Fans.proved s)

#print axioms proved
end UpperPass
