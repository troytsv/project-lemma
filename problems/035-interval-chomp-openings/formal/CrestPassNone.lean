import CrestPassNoneEast
import CrossShore
namespace Screen.Coast
open Narrow.Shore

theorem crestNone {a c k m : Nat} (s : Bounds a c k m) : Screen.Coast.none a c k m :=
  Slack.complete s (fun _ h=>Lower.mirror s h (shells s))

#print axioms crestNone
end Screen.Coast
