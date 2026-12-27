import DuoPassShapes
import DuoPassParity
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

open Current.Wide.Arch
set_option maxHeartbeats 1800000
variable {u v : Nat}

def joints (m u v : Nat) := 3≤u ∧ u≤m ∧ 4≤v ∧ v≤m ∧ (u=m ∨ v=4)
def strand (a m u v : Nat) : Board := fun z =>
  (z<5*a ∧ z≠4*a+2 ∧ z≠4*a+u ∧ z≠5*a-m-1+v) ∨ z=5*a+1

def innerMove (a m u v x : Nat) :=
  if x=4*a+1 then (if u=3 then 4*a+4 else 4*a+3)
  else if x=5*a+1 then 3*a+2
  else if 4*a<x then 4*a
  else if x=3*a+1 then 3*a+3
  else if x=3*a+2 then 5*a+1
  else if (x-3*a)%2=0 then (if x<3*a+v then 3*a+m+2 else 3*a+1)
  else if x<3*a+v then 3*a+1
  else if x≤3*a+u then 5*a+1
  else 3*a+m+2

def bandMove (a m x : Nat) := (3*a<x ∧ x≤3*a+m) ∨ 4*a<x

theorem strandClosed (s : Params a c r m) (h : 10≤m) (e : joints m u v) :
    closed a c (strand a m u v) := by
  have := s.length; have := s.cm; have := s.away
  unfold joints at e
  unfold closed strand D; constructor <;> intros <;> omega

theorem strandMove (s : Params a c r m) (h : 10≤m) (e : joints m u v)
    (k : bandMove a m x) :
    typed a c (strand a m u v) x (innerMove a m u v x) ∧
    (D a c x (5*a+1) ∨ D a c (innerMove a m u v x) (5*a+1)) := by
  have := s.length; have := s.cm; have := s.away
  unfold joints at e
  unfold bandMove at k
  unfold typed strand D innerMove
  repeat' split
  all_goals omega

theorem strandBound (s : Params a c r m) (h : 10≤m) (e : joints m u v)
    (k : bandMove a m x) :
    let P := upon a c (strand a m u v)
    let z := innerMove a m u v x
    cut a c P x z ∧ ∀ y, duo a c P x z y → y<5*a := by
  obtain ⟨t,d⟩ := strandMove s h e k
  refine ⟨t.valid s,?_⟩
  intro y f
  rcases f.1.1.1 with g|g
  · exact g.1
  subst y
  exact False.elim (d.elim f.1.2 f.2)

theorem lowAttack (s : Params a c r m) (h : 10≤m) (p : hold a c P)
    (e : x≤3*a ∨ 3*a+m<x ∧ x<4*a-m) : ¬goodAt a c off P x := by
  have := s.cm; have := s.length; have := s.away; have := s.even; have := s.em
  have size : Size a c (a-c) m := ⟨by omega,by omega,by omega,by omega,by omega⟩
  have q := frontRoom size.region (by omega) p
  rcases e with v|v
  · exact CoastPass.initial size s.em q (by omega) v
  have o := CoastPass.center size s.em q (by omega) (j:=x-3*a) (by omega) (by omega)
  rw [show 3*a+(x-3*a)=x by omega] at o
  exact o.reject

#print axioms strandBound
#print axioms lowAttack

end
end Screen.DuoPass

