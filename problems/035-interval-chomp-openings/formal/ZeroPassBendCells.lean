import ZeroPassHBoth
import CoastPassEarly
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

namespace Bend
def orbit : List (Nat × Nat) := [(181,1),(182,0),(735,0),(736,1)]
def atJ (P : Board) (a i : Nat) : Joint := ⟨ink P (3*a+i),true,false,true⟩
def cost (P : Board) (a i : Nat) := pop (CrestPass.hole a P) 4 (i+1)

theorem start (j : Nat) (l : 3≤j) (e : cost P a (j+1)%2=0) :
    (openAt behindH dropD (atJ P a (j+1)) 6,cost P a j%2) ∈ orbit := by
  · unfold cost at e ⊢
    rw [grow _ (by omega)] at e
    by_cases b : P (3*a+(j+1))
    · rw [bit0 (show ¬CrestPass.hole a P (j+1) from fun z=>z b)] at e
      rw [atJ,onB.mpr b,show pop (CrestPass.hole a P) 4 (j+1)%2=0 by omega];decide +kernel
    rw [bit1 (show CrestPass.hole a P (j+1) from b)] at e
    rw [atJ,offB.mpr b,show pop (CrestPass.hole a P) 4 (j+1)%2=1 by omega];decide +kernel

theorem pairStep (j : Nat) (l : 3≤j) (e : (t,cost P a (j+2)%2) ∈ orbit) :
    (stride (atJ P a (j+2)) (atJ P a (j+1)) t,cost P a j%2) ∈ orbit := by
  have z : (orbit.all fun v=>[true,false].all fun u=>[true,false].all fun w=>
    decide ((stride ⟨w,true,false,true⟩ ⟨u,true,false,true⟩ v.1,
      (v.2+(if u then 0 else 1)+(if w then 0 else 1))%2) ∈ orbit))=true := by decide +kernel
  have step (u w : Bool) := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp z _ e) u (by cases u <;> decide)) w (by cases w <;> decide)
  have h:=of_decide_eq_true (step (ink P (3*a+(j+1))) (ink P (3*a+(j+2))))
  have d (t) : (if ink P (3*a+t) then 0 else 1)=bit (CrestPass.hole a P) t := by
    by_cases b : P (3*a+t)
    · rw [onB.mpr b,bit0 (show ¬CrestPass.hole a P t from fun z=>z b)];rfl
    rw [offB.mpr b,bit1 (show CrestPass.hole a P t from b)];rfl
  change (stride (atJ P a (j+2)) (atJ P a (j+1)) t,
    (cost P a (j+2)%2+_+_)%2) ∈ orbit at h
  rw [d,d] at h
  suffices (cost P a (j+2)%2 + bit (CrestPass.hole a P) (j+1) + bit (CrestPass.hole a P) (j+2))%2=cost P a j%2 by rwa [this] at h
  unfold cost; rw [grow _ (by omega),grow _ (by omega)];omega

theorem read {R : Board} (n : Nat) (e : (t,cost P a (3+2*n)%2) ∈ orbit)
    (base : ∀ i,4≤i → i≤3+2*n → joint a k R i=atJ P a i)
    (one : joint a k R 1=Profile.pair) (two : joint a k R 2=Profile.first)
    (three : joint a k R 3=Profile.first) :
    CrestRead.inside (joint a k R) Profile.right n t=1 := by
  induction n generalizing t with
  | zero =>
    have d : cost P a (3+2*0)=0 := pop0 (by intros;omega)
    rw [d] at e
    simp [orbit] at e
    rw [CrestRead.inside,one,two,three]
    rcases e with rfl|rfl <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,base _ (by omega) (by omega),base _ (by omega) (by omega)]
    exact ih (pairStep (3+2*n) (by omega) e) (fun _ l u=>base _ l (by omega))
end Bend

end
end Screen.DuoPass.FifthHigh.ZeroRead
