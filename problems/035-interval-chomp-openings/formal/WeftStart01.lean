import WeftStartGate
import WeftTables01
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens01 : Opens B01 1 := by
  apply Gate.opens
  decide +kernel
#print axioms opens01
end Interval.Rotor.Weft
