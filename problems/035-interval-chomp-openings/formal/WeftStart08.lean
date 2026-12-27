import WeftStartGate
import WeftTables08
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens08 : Opens B08 8 := by
  apply Gate.opens
  decide +kernel
#print axioms opens08
end Interval.Rotor.Weft
