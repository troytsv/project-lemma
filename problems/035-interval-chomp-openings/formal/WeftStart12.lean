import WeftStartGate
import WeftTables12
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens12 : Opens B12 12 := by
  apply Gate.opens
  decide +kernel
#print axioms opens12
end Interval.Rotor.Weft
