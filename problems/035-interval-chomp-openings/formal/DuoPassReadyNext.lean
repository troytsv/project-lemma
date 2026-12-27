import DuoPassRig
import DuoPassFilmFirst
import CoastPassHField
namespace Screen.DuoPass
open Interval Layers Screen.Coast
noncomputable section
variable {a c k r m : Nat}

theorem firstRow (s:Bounds a c k m) :
    ∀ i j, Screen.slot m i → 4≤i → 6*a+i-m≤j → j<6*a-1 →
      Loss a c off (board a c i (j+1-5*a) 0 i (atPt j) nil) :=
  Film.forward s (fun {_} {_} {_} h e=>Film.Field.lastH s h e)

theorem nextBound (s:Params a c r m) (h:10≤m) (w:3*m≤r) :
    ∀ Q i, Screen.slot m i → 4≤i → Loss a c off (cut a c (seed a c m Q) (4*a+i)) →
      ¬Q r ∧ Q (r+1) ∧ ¬Q (r+2) ∧ Q (r+3) :=
  let b:=bounds s h w
  next s (row s h w (firstRow b) (Film.last b))

#print axioms firstRow
#print axioms nextBound
end
end Screen.DuoPass
