import FanFifthTrickle
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

def tide : List (Nat × Joint) := [(125,solid),(444,solid),(448,behindH),(450,solid)]
def kind : List Joint := [solid,behindH]
theorem surf : (tide.all fun x=>
    decide (doneAt solid solid behindH right (stride x.2 behindH x.1)=1) &&
      (kind.all fun v=>decide ((stride x.2 v x.1,v)∈tide)))=true := by decide +kernel

theorem tideRead {g : Nat → Joint} (n z : Nat) (b:1≤n)
    (h : (z,g (3+2*n))∈tide) (a1:g 1=behindH) (a2:g 2=solid) (a3:g 3=solid) (a4:g 4=behindH)
    (p : ∀ j, 5≤j → j+1≤3+2*n → j%2=1 → g j=g (j+1) ∧ g j∈kind) :
    CrestRead.inside g right n z=1 := by
  cases n with
  | zero => omega
  | succ n =>
    induction n generalizing z with
    | zero =>
      rw [CrestRead.inside,CrestRead.inside,a4,a3,a2,a1]
      exact of_decide_eq_true ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp surf _ h)).1)
    | succ n ih =>
      rw [CrestRead.inside]
      apply ih _ (by omega) _ (fun _ l u t=>p _ l (by omega) t)
      obtain ⟨d,w⟩:=p (3+2*(n+1)) (by omega) (by omega) (by omega)
      have k₁:=List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp surf _ h)).2) _ w
      rw [←d];exact of_decide_eq_true k₁

theorem trickRead {g:Nat → Joint} (n z : Nat) (t:Bool) (b:1≤n) (v:z=128 ∨ z=499)
    (a1:g 1=spr) (a2:g 2=⟨!t,true,false,true⟩)
    (a3:g 3=first) (a4:g 4=⟨false,false,false,true⟩)
    (p : ∀ j, 5≤j → j≤3+2*n → g j=behindH) :
    CrestRead.inside g ⟨true,t,false⟩ n z=1 := by
  cases n with
  | zero => omega
  | succ n =>
    induction n generalizing z with
    | zero =>
      rw [CrestRead.inside,CrestRead.inside,p 5 (by omega) (by omega),a4,a3,a2,a1]
      rcases v with rfl|rfl <;> cases t <;> decide +kernel
    | succ n ih =>
      rw [CrestRead.inside,p _ (by omega) (by omega),p _ (by omega) (by omega)]
      apply ih _ _ (by omega) (fun _ l u=>p _ l (by omega))
      rcases v with rfl|rfl <;> decide +kernel

end
end Screen.DuoPass.FanFifth
