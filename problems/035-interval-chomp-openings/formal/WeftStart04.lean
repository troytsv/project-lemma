import WeftStartGate
import WeftTables04
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens04 : Opens B04 4 := by
  apply Gate.opens
  decide +kernel
#print axioms opens04
end Interval.Rotor.Weft
