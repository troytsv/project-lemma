import TiltLastDeck
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



def marker : List (Nat × Nat × Nat) := [
  (110,1,1),(111,1,0),(98,0,1),(112,1,0),(113,1,0),(86,0,1),(105,1,1),
  (60,0,1),(114,1,0),(81,0,0),(100,1,1),(371,1,1),(101,0,0)]

def marks : List Joint := [crown true,crown false,lost true,lost false]

theorem markStep {p q : Joint} (v : p ∈ marks) (w : q ∈ marks)
    (h : (x,(y+space q.q+space p.q)%2,z+space q.u+space p.u) ∈ marker) :
    (stride p q x,y%2,z) ∈ marker := by
  have ok : (marker.all fun s=>marks.all fun p=>marks.all fun q=>
      if space q.u+space p.u≤s.2.2 then
        decide ((stride p q s.1,(s.2.1+space q.q+space p.q)%2,s.2.2-(space q.u+space p.u)) ∈ marker)
      else true)=true := by decide +kernel
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ v) _ w
  dsimp only at t
  rw [ite_eq_left (by omega),show ((y+space q.q+space p.q)%2+space q.q+space p.q)%2=y%2 by omega,
    show z+space q.u+space p.u-(space q.u+space p.u)=z by omega] at t
  exact of_decide_eq_true t

theorem markEnd {p q : Joint} (v : p ∈ marks) (w : q ∈ marks)
    (h : (x,(1+space q.q+space p.q)%2,space q.u+space p.u) ∈ marker) :
    doneAt p q (crown false) Profile.right x=1 := by
  have ok : (marker.all fun s=>marks.all fun p=>marks.all fun q=>
      if space q.u+space p.u=s.2.2 ∧ (1+space q.q+space p.q)%2=s.2.1 then
        doneAt p q (crown false) Profile.right s.1 == 1 else true)=true := by decide +kernel
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ v) _ w
  simpa only [and_self,↓reduceIte,beq_iff_eq] using t

def gapU (i t : Nat) := if i≤t then 1 else 0

theorem markRead (n : Nat)
    (h : (x,lo a P (3+2*n)%2,gapU i (3+2*n)) ∈ marker)
    (g : ∀ j, 1≤j → j≤3+2*n → joint a k P j ∈ marks)
    (b : ∀ j, 1≤j → j≤3+2*n → (P (2*a+k+j) ↔ j≠i))
    (one : joint a k P 1=crown false) (l : 2≤i) :
    CrestRead.inside (joint a k P) Profile.right n x=1 := by
  have eq (j) (d : 1≤j) (r : j≤3+2*n) :
      gapU i j = gapU i (j-1)+space (joint a k P j).u := by
    unfold gapU joint
    by_cases e : j=i
    · rw [offB.mpr (mt (b j d r).mp (by omega))]
      unfold space;simp;split <;> split <;> omega
    rw [onB.mpr ((b j d r).mpr e)]
    unfold space;simp;split <;> split <;> omega
  induction n generalizing x with
  | zero =>
    rw [CrestRead.inside,one]
    refine markEnd (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) ?_
    change (x,lo a P 3%2,gapU i 3) ∈ marker at h
    rw [show 3=1+1+1 by rfl,loGrow a k,loGrow a k,loGrow a k 0,one,
      show lo a P 0=0 from pop0 (by intro z d r;omega),
      eq 3 (by omega) (by omega),eq 2 (by omega) (by omega),show gapU i 1=0 by unfold gapU;split <;> omega,
      Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ n ih =>
    rw [CrestRead.inside]
    refine ih ?_ (fun j d r=>g j d (by omega)) (fun j d r=>b j d (by omega)) (fun j d r=>eq j d (by omega))
    rw [show 3+2*(n+1)=3+2*n+2 by omega,loGrow a k,loGrow a k,
      eq (3+2*n+2) (by omega) (by omega),show 3+2*n+2-1=3+2*n+1 by omega,eq (3+2*n+1) (by omega) (by omega),show 3+2*n+1-1=3+2*n by omega] at h
    exact markStep (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) h
#print axioms markRead

end Tilt
end
end Screen.DuoPass.FifthHigh

