import WeftStartGate
import WeftTables13
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens13 : Opens B13 13 := by
  apply Gate.opens
  decide +kernel
#print axioms opens13
end Interval.Rotor.Weft
