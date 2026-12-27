import WeftStartGate
import WeftTables07
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens07 : Opens B07 7 := by
  apply Gate.opens
  decide +kernel
#print axioms opens07
end Interval.Rotor.Weft
