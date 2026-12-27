import WeftStartGate
import WeftTables03
namespace Interval.Rotor.Weft
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem opens03 : Opens B03 3 := by
  apply Gate.opens
  decide +kernel
#print axioms opens03
end Interval.Rotor.Weft
