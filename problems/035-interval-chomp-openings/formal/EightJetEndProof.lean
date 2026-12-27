import EightJetEndP0
import EightJetEndP128
import EightJetEndP1152
import EightJetEndP2176
import EightJetEndP3200
import EightJetEndP4224
import EightJetEndP5248
import EightJetEndP6272
import EightJetEndP7296
import EightJetEndP8320
import EightJetEndP9344
import EightJetEndP10368
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem verified : Slice registry total 0 total := Slice.join (Slice.join (Slice.join (Slice.join (Slice.join (Slice.join (Slice.join (Slice.join (Slice.join (Slice.join (Slice.join (page0) page128) page1152) page2176) page3200) page4224) page5248) page6272) page7296) page8320) page9344) page10368
#print axioms verified
end
end Interval.Eight.Jet.End
