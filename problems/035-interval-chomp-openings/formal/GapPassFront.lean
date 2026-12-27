import GapPassFrontLaw
import CrossShore
import DuoPassShore
namespace Screen.Coast.Wing
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open CrestPass Narrow Narrow.Shore


theorem front (s : Bounds a c k n) (x) (l : a-2≤x) (u : x≤a) :
    Fixed a c n (flat a c x) 0 (lowReply a n (x+n-a)) :=
  Front.front s (fun h g e=>Lower.mirror s h (shells s) g e) x l u

theorem third (s : Bounds a c k n) (x) (l : a-2≤x) (u : x<a) :
    Fixed a c n (last a c n x) 0 (lowReply a (n-2) (n-2)) :=
  Front.third s (fun h g e=>Lower.mirror s h (shells s) g e) x l u

#print axioms front
#print axioms third
end
end Screen.Coast.Wing
