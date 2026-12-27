import WeftStartGate
import WeftTables02
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens02 : Opens B02 2 := by
  apply Gate.opens
  decide +kernel
#print axioms opens02
end Interval.Rotor.Weft
