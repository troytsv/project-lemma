import DuoPassReadyNext
import CrestPassMiddle
import FanFifthEnds

namespace Screen.DuoPass
open Interval Layers Screen.Coast
noncomputable section
variable {a c r m : Nat}

theorem ready (s:Params a c r m) (h:10≤m) (w:3*m≤r) : Rig a c m :=
  let b:=bounds s h w
  ⟨FanFifth.ends s h w, Middle.inner b,
    firstRow b,Film.last b⟩

theorem certified (s:Params a c r m) (h:10≤m) (w:3*m≤r) :
    (∀ Q, Loss a c off (cut a c (seed a c m Q) (4*a+2)) →
      strip r m Q%2=1 ∧ ¬((Q r ∨ Q (r+1)) ∧ Q (r+2) ∧ Q (r+3))) ∧
    (∀ Q i, Screen.slot m i → 4≤i → Loss a c off (cut a c (seed a c m Q) (4*a+i)) →
      ¬Q r ∧ Q (r+1) ∧ ¬Q (r+2) ∧ Q (r+3)) :=
  rig s h w (ready s h w)

#print axioms ready
#print axioms certified
end
end Screen.DuoPass
