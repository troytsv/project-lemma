import WeftStartGate
import WeftTables14
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens14 : Opens B14 14 := by
  apply Gate.opens
  decide +kernel
#print axioms opens14
end Interval.Rotor.Weft
