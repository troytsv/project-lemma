import CrestPassSettle
import CoastPassMatched
namespace Screen.RowTwo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Board}
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

-- The second component is the number of absent Q cells read so far, modulo two.
def states : List (Nat × Nat) :=
  [(171,0),(172,1),(174,1),(175,0),(176,1),(177,0),(178,0),(179,1),
   (193,1),(194,0),(195,0),(196,1),(197,0),(198,1),(199,1),(200,0),
   (205,0),(206,1),(211,1),(212,0),(214,0),(215,0),(216,1),(217,1),
   (631,0),(653,1),(660,1),(689,0),(690,1),(691,1),(692,0),(727,1),
   (729,0),(730,1),(731,0),(773,0),(774,1),(790,0)]

theorem enterOK : (rim.all fun p => glyphs.all fun u=>glyphs.all fun v=>glyphs.all fun w=>
    decide ((openAt u v w p.1,(p.2+gap u+gap v+gap w)%2) ∈ states))=true := by decide +kernel

theorem nextOK : (states.all fun p=>glyphs.all fun u=>glyphs.all fun v=>
    decide ((stride u v p.1,(p.2+gap u+gap v)%2) ∈ states))=true := by decide +kernel

theorem finishOK : (states.all fun p=>glyphs.all fun u=>glyphs.all fun v=>glyphs.all fun w=>
    if v.q=false ∧ w.q=true then
      doneAt u v w ⟨true,true,decide ((p.2+gap u+gap v+gap w)%2=0)⟩ p.1 == 1
    else true)=true := by decide +kernel
#print axioms nextOK
#print axioms finishOK
end
end Screen.RowTwo
