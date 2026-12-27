import FanFifthAct
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
def states (e : Bool) : List (Nat × Nat) :=
  if e then [(176,0),(178,1)] else
  [(171,0),(172,1),(174,1),(175,0),(205,0),(206,1),(211,1),(212,0),(214,0),(217,1),
    (631,0),(653,1),(660,1),(727,1),(729,0),(790,0)]

theorem firstCycle : (rim.all fun r=>glyphs.all fun u=>glyphs.all fun v=>glyphs.all fun w=>
  if u.h=false ∧ w.h=false then
    decide ((openAt u v w r.1,(1+r.2+space u.q+space v.q+space w.q)%2) ∈ states v.h)
  else true) = true := by decide +kernel

theorem runCycle (e : Bool) : ((states e).all fun r=>glyphs.all fun u=>glyphs.all fun v=>
    decide ((stride u v r.1,(r.2+gap u+gap v)%2)∈states e)) = true := by
  cases e <;> decide +kernel

theorem endCycle (e : Bool) : ((states e).all fun r=>glyphs.all fun u=>glyphs.all fun v=>glyphs.all fun w=>
    if (gap u+gap v+space w.h+w.q.toNat)%2=r.2 then
      decide (doneAt u v w ⟨true,true,e⟩ r.1=1)
    else true) = true := by
  cases e <;> decide +kernel

#print axioms endCycle
end
end Screen.DuoPass.FanFifth
