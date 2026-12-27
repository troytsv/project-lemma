import WeftStartGate
import WeftTables17
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens17 : Opens B17 17 := by
  apply Gate.opens
  decide +kernel
#print axioms opens17
end Interval.Rotor.Weft
