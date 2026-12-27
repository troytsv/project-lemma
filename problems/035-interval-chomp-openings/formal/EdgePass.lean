import EdgePassLow
import EdgeEndsOpen
import EdgeFinish
namespace EdgePass
open Rim
theorem proved {a c : Nat} (s : Rim.Size a c) : Rim.boundary a c := by
  have w := strips s
  have b := EdgeFinish.support s (EdgeEnds.baseSupport s w)
  exact combine s (fun l r => EdgeEnds.negative s w b l r)
    (fun l r => EdgeFinish.exclude s w b l r)

#print axioms proved
end EdgePass
