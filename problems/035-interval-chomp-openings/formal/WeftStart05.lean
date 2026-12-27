import WeftStartGate
import WeftTables05
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens05 : Opens B05 5 := by
  apply Gate.opens
  decide +kernel
#print axioms opens05
end Interval.Rotor.Weft
