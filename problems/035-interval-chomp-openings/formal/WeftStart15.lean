import WeftStartGate
import WeftTables15
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens15 : Opens B15 15 := by
  apply Gate.opens
  decide +kernel
#print axioms opens15
end Interval.Rotor.Weft
