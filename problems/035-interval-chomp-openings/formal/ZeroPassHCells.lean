import ZeroPassLift
import CrestPassDawnJoin
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable {p q w : Joint}

def tab (u : Nat) : List (Nat × Nat) :=
  if u=0 then [(196,0),(195,1)] else
    if u=1 then [(199,0),(215,1)] else [(216,0),(200,1)]

def readPair (p q : Joint) : Nat := if p.h then if q.h then 2 else 1 else 0
def move (u : Nat) (p q : Joint) := if u=2 then readPair p q else u

theorem enter (h : (s,b) ∈ CrestPass.rim)
    (l : p ∈ glyphs) (f : p.h=true) (z : q ∈ glyphs)
    (t : w ∈ glyphs) (r : w.q=true) :
    (openAt p q w s,(1+b+gap p+gap q+gap w)%2) ∈ tab (readPair q w) := by
  have v : (CrestPass.rim.all fun d=>glyphs.all fun u=>glyphs.all fun a=>glyphs.all fun g=>
    if u.h && g.q then
      decide ((openAt u a g d.1,(1+d.2+gap u+gap a+gap g)%2) ∈ tab (readPair a g))
      else true) = true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp v _ h) _ l) _ z) _ t
  simpa only [f,r,ite_true,Bool.and_self,decide_eq_true_eq] using g

theorem walk (d : u≤2) (h : (s,(x+gap q+gap p)%2) ∈ tab u)
    (l : p ∈ glyphs) (f : p.q=true) (z : q ∈ glyphs) (t : q.q=true) :
    (stride p q s,x%2) ∈ tab (move u p q) := by
  have v : ((tab u).all fun d=>glyphs.all fun a=>glyphs.all fun g=>
    if a.q && g.q then
      decide ((stride a g d.1,(d.2+gap a+gap g)%2) ∈ tab (move u a g)) else true) = true := by
    have r : u=0 ∨ u=1 ∨ u=2:=by omega
    rcases r with rfl|rfl|rfl <;> decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp v _ h) _ l) _ z
  rw [show ((x+gap q+gap p)%2+gap p+gap q)%2=x%2 by omega] at g
  simpa only [f,t,ite_true,Bool.and_self,decide_eq_true_eq] using g

theorem finish (d : u≤1) (h : (s,(gap w+gap q+gap p)%2) ∈ tab u)
    (l : p ∈ glyphs) (f : p.q=false) (z : q ∈ glyphs) (t : q.q=true)
    (y : w ∈ glyphs) (a : w.q=false) :
    doneAt p q w Profile.right s=u := by
  have v : ((tab u).all fun d=>glyphs.all fun i=>glyphs.all fun j=>glyphs.all fun k=>
    if (!i.q && j.q && !k.q) && decide ((gap k+gap j+gap i)%2=d.2) then
      doneAt i j k Profile.right d.1 == u else true) = true := by
    have r : u=0 ∨ u=1:=by omega
    rcases r with rfl|rfl <;> decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp v _ h) _ l) _ z) _ y
  simpa [f,t,a] using g

#print axioms enter
#print axioms walk
#print axioms finish

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
