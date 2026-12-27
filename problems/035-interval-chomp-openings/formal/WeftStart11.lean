import WeftStartGate
import WeftTables11
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens11 : Opens B11 11 := by
  apply Gate.opens
  decide +kernel
#print axioms opens11
end Interval.Rotor.Weft
