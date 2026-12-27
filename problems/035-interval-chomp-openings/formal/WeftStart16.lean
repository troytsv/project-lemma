import WeftStartGate
import WeftTables16
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens16 : Opens B16 16 := by
  apply Gate.opens
  decide +kernel
#print axioms opens16
end Interval.Rotor.Weft
