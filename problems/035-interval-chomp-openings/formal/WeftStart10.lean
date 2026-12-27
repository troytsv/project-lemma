import WeftStartGate
import WeftTables10
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens10 : Opens B10 10 := by
  apply Gate.opens
  decide +kernel
#print axioms opens10
end Interval.Rotor.Weft
