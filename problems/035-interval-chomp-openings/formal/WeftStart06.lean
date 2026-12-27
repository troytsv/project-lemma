import WeftStartGate
import WeftTables06
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens06 : Opens B06 6 := by
  apply Gate.opens
  decide +kernel
#print axioms opens06
end Interval.Rotor.Weft
