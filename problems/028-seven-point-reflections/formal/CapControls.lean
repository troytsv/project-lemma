import CapPilot
import CapPickTest

namespace Route38.Control
open Route7 Route38.Packets
set_option maxRecDepth 80000
set_option maxHeartbeats 0

theorem tooFew : broad M30.1 [] = false := by decide +kernel

theorem shortProof : checks centres (S02,qS02.2.1,qS02.2.2.1,qS02.2.2.2.tail) = false := by
  decide +kernel

theorem noChild : checks (select levels []) qM389 = false := by decide +kernel

theorem doubleChoice : admitRule M389
    (.ask (6,0,0,0) (0,0,0,0) (0,2,0,0) (0,2,0,0)) = false := by decide +kernel

theorem badAxis : line M389.1 (0,0,1,0) = false := by decide +kernel

end Route38.Control
