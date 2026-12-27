import ZeroPassWipe
import CrestPassSingle
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear

def stem : List (Nat × Nat) := [(176,0),(178,1),(179,0),(731,1),(691,0),(689,1)]
def chars : List Joint := [solid,behindH]
def top : Tip := ⟨true,true,true⟩

theorem shift {p q : Joint} (g:(r,(b+gap q+gap p)%2)∈stem) (u:p∈chars) (v:q∈chars) :
    (stride p q r,b%2)∈stem:=by
  have d: (stem.all fun t=>chars.all fun x=>chars.all fun y=>
    decide ((stride x y t.1,(t.2+gap y+gap x)%2)∈stem))=true:=by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ g) _ u) _ v
  rw [show ((b+gap q+gap p)%2+gap q+gap p)%2=b%2 by omega] at h
  exact of_decide_eq_true h

theorem finish {p q : Joint} (g:(r,(0+gap q+gap p)%2)∈stem) (u:p∈chars) (v:q∈chars) :
    doneAt p q behindH top r=1:=by
  have d: (stem.all fun t=>chars.all fun x=>chars.all fun y=>
    if (0+gap y+gap x)%2=t.2 then doneAt x y behindH top t.1 == 1 else true)=true:=by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ g) _ u) _ v
  rw [ite_eq_left rfl] at h;exact beq_iff_eq.mp h

def run (a k n r:Nat) (P:Board) : Prop:=CrestRead.inside (joint a k P) top n r=1

theorem loop (n:Nat) (one:joint a k P 1=behindH)
    (f:∀ j,2≤j→j≤3+2*n→joint a k P j∈chars)
    (g:(r,CrestPass.remains a k P (3+2*n)%2)∈stem) : run a k n r P:=by
  unfold run
  induction n generalizing r with
  | zero =>
    rw [CrestRead.inside,one]
    have e:CrestPass.remains a k P 1=0:=by
      have l:ink P (3*a+k+1)=true:=congrArg Joint.h one
      rw [Nat.add_assoc,onB] at l
      unfold CrestPass.remains
      rw [grow _ (by omega:k+1≤k+1),bit0 (show ¬CrestPass.hole a P (k+1) from fun t=>t l),
        pop0 (by intros;omega),pop0 (by intros;omega)]
    rw [show 3+2*0=1+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega),e] at g
    exact finish g (f _ (by omega) (by omega)) (f _ (by omega) (by omega))
  | succ n ih =>
    rw [CrestRead.inside]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega)] at g
    exact ih (fun j l u=>f _ l (by omega)) (shift g (f _ (by omega) (by omega)) (f _ (by omega) (by omega)))

theorem runPlain (n:Nat) (one:joint a k P 1=behindH)
    (pair:joint a k P 2=behindH)
    (f:∀ j,3≤j→j≤3+2*n→joint a k P j=solid) (g:r=175 ∨ r=212) :
    run a k n r P:=by
  unfold run
  induction n generalizing r with
  | zero =>
    rw [CrestRead.inside,one,pair,f _ (by omega) (by omega)]
    rcases g with rfl|rfl <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega)]
    exact ih (fun j l u=>f _ l (by omega)) (by rcases g with rfl|rfl <;> decide +kernel)

theorem marked (n:Nat) (one:joint a k P 1=behindH) (pair:joint a k P 2=behindH)
    (f:∀ t,3≤t→t≤3+2*n→joint a k P t=if t=j then behindH else solid)
    (l:4≤j) (u:j≤3+2*n) : run a k n 206 P:=by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold run
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega)]
    by_cases v:j≤3+2*n
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),show stride solid solid 206=206 by decide +kernel]
      exact ih (fun j l u=>f _ l (by omega)) v
    apply runPlain n one pair (by intro t l u;rw [f _ l (by omega),ite_eq_right (by omega)])
    rcases (by omega : 3+2*n+2=j ∨ 3+2*n+1=j) with d|d
    · rw [ite_eq_left d,ite_eq_right (by omega)];decide +kernel
    rw [ite_eq_right (by omega),ite_eq_left d];decide +kernel

#print axioms loop
#print axioms marked

end Shear
end
end Screen.DuoPass.FifthHigh
