import WeftStartGate
import WeftTables09
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens09 : Opens B09 9 := by
  apply Gate.opens
  decide +kernel
#print axioms opens09
end Interval.Rotor.Weft
