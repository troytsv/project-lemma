import FanFifthReturn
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

def meter (a k : Nat) (P : Board) (i : Nat) :=
  pop P (3*a+2) (3*a+i+1) + pop P (3*a+k+2) (3*a+k+i+1)
theorem tick (a k : Nat) (P : Board) (l : 1≤i) :
    meter a k P (i+1)=meter a k P i+weight (joint a k P (i+1)) := by
  have val (j) : (ink P j).toNat=bit P j := by
    rcases digit P j with h|h
    · rw [onB.mpr h.2,h.1];rfl
    rw [offB.mpr h.2,h.1];rfl
  unfold meter
  rw [grow _ (by omega),grow _ (l:=3*a+k+2) (by omega)]
  simp only [joint,weight,val,←Nat.add_assoc];omega

structure Clock where
  states : List (Nat × Nat × Nat)
  body : List Joint
  foot : List (Joint × Joint)
  top : Bool

def Clock.valid (t : Clock) :=
  t.states.all fun r=>t.body.all fun u=>
    (t.body.all fun v=>
      if space u.u+space v.u≤r.2.2 then
        decide ((stride u v r.1,(r.2.1+weight u+weight v)%2,r.2.2-(space u.u+space v.u)) ∈ t.states)
      else true) &&
    (t.foot.all fun v=>
      if r.2.1=(weight u+weight v.1)%2 ∧ r.2.2=space u.u then
        decide (doneAt u v.1 v.2 ⟨true,true,t.top⟩ r.1=1)
      else true)

theorem Clock.read {t : Clock} (w : t.valid=true) (n y z : Nat)
    (lo : 4≤y)
    (body : ∀ j, 3≤j → j≤3+2*n → joint a k P j ∈ t.body)
    (num : ∀ j, 3≤j → j≤3+2*n → space (joint a k P j).u=if j=y then 1 else 0)
    (foot : (joint a k P 2,joint a k P 1)∈t.foot)
    (h : (z,meter a k P (3+2*n)%2,if y≤3+2*n then 1 else 0)∈t.states) :
    CrestRead.inside (joint a k P) ⟨true,true,t.top⟩ n z=1 := by
  induction n generalizing z with
  | zero =>
    have r:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp w _ h) _
      (body 3 (by omega) (by omega)))
    have v:=List.all_eq_true.mp r.2 _ foot
    rw [ite_eq_left ?_,decide_eq_true_eq] at v
    · exact v
    have zz : meter a k P 1=0 := by
      unfold meter;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
    rw [show 3+2*0=3 by omega,tick _ _ _ (i:=2) (by omega),tick _ _ _ (i:=1) (by omega),
      zz,num _ (by omega) (by omega)]
    simp only [Nat.reduceAdd];constructor <;> repeat' first | omega | split
  | succ n ih =>
    rw [CrestRead.inside]
    let j:=3+2*n
    have r:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp w _ h) _
      (body (j+2) (by unfold j;omega) (by unfold j;omega)))
    have v:=List.all_eq_true.mp r.1 _ (body (j+1) (by unfold j;omega) (by unfold j;omega))
    have z₁:=num (j+1) (by unfold j;omega) (by unfold j;omega)
    have z₂:=num (j+2) (by unfold j;omega) (by unfold j;omega)
    simp only at v
    rw [ite_eq_left ?_,decide_eq_true_eq] at v
    · apply ih _ (fun l p q=>body _ p (by omega)) (fun l p q=>num _ p (by omega))
      have h₁:=tick a k P (i:=j+1) (by omega)
      rw [show j+1+1=j+2 by omega] at h₁
      have h₂:=tick a k P (i:=j) (by unfold j;omega)
      rw [show 3+2*(n+1)=j+2 by unfold j;omega,show (meter a k P (j+2)%2+
        weight (joint a k P (j+2))+weight (joint a k P (j+1)))%2=meter a k P j%2 by omega,
        show (if y≤j+2 then 1 else 0)-(space (joint a k P (j+2)).u+
          space (joint a k P (j+1)).u)=(if y≤j then 1 else 0) by rw [z₁,z₂];repeat' first | omega | split] at v
      exact v
    rw [z₁,z₂];unfold j;repeat' first | omega | split

end
end Screen.DuoPass.FanFifth
