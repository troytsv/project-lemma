import ZeroPassOddLow
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

inductive Test | rimQ | coreQ | wiped | highQ deriving DecidableEq

def Test.states : Test → List (Nat × Nat × Bool)
  | .rimQ => [(130,0,false),(130,0,true),(131,1,false),(131,1,true),(143,1,false),
      (146,0,false),(146,0,true),(204,0,false),(488,0,true),(497,0,false),(516,1,true),(519,1,false)]
  | .coreQ => [(460,1,false),(460,1,true),(513,0,false),(513,0,true),(544,1,false)]
  | .wiped => [(132,0,false),(520,1,true),(521,1,false),(522,0,false),(522,0,true)]
  | .highQ => [(176,0,false),(176,0,true),(177,1,false),(177,1,true),(178,1,false),(178,1,true),
      (197,1,false),(197,1,true),(199,0,false),(199,0,true),(690,0,false),(692,1,false),
      (692,1,true),(730,0,true),(774,0,false)]

def Test.letters : Test → List Joint
  | .rimQ => glyphs
  | .wiped => [⟨true,true,false,true⟩,⟨false,true,false,true⟩]
  | _ => [⟨true,true,true,true⟩,⟨false,true,true,true⟩]

def Test.short : Test → Bool
  | .rimQ | .coreQ => false
  | _ => true

def litPair (u v : Joint) (e : Bool) : Bool := v.q || (!u.q && e)

theorem again (g : Test) {u v : Joint} {e : Bool}
    (t : (s,(x+gap v+gap u)%2,e) ∈ g.states) (p : u ∈ g.letters) (q : v ∈ g.letters) :
    (stride u v s,x%2,litPair u v e) ∈ g.states := by
  have ok : (g.states.all fun r => g.letters.all fun u => g.letters.all fun v =>
    decide ((stride u v r.1,(r.2.1+gap v+gap u)%2,litPair u v r.2.2) ∈ g.states))=true :=
    by cases g <;> decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q
  rw [show ((x+gap v+gap u)%2+gap v+gap u)%2=x%2 by omega] at h
  exact of_decide_eq_true h

theorem endHit (g : Test) {u v w : Joint} {e : Bool}
    (t : (s,(gap w+gap v+gap u)%2,e) ∈ g.states)
    (p : u ∈ g.letters) (q : v ∈ g.letters) (r : w ∈ g.letters)
    (f : w.q=false) (b : g.short || litPair u v e) :
    doneAt u v w Profile.right s=1 := by
  have ok : (g.states.all fun r => g.letters.all fun u => g.letters.all fun v => g.letters.all fun w =>
    if w.q=false ∧ (g.short || litPair u v r.2.2) = true ∧ (gap w+gap v+gap u)%2=r.2.1 then
      doneAt u v w Profile.right r.1 == 1 else true)=true := by cases g <;> decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q) _ r
  simpa only [f,b,and_self,↓reduceIte,beq_iff_eq] using h

end
end Screen.DuoPass.FifthHigh.ZeroRead
