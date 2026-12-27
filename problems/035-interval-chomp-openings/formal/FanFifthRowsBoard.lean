import FanFifthRowsWalk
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
open FifthHigh FifthHigh.ZeroRead
namespace Torch
variable {b : Nat}

theorem board (s : Bounds a c k m) (l : 2≤b) (u : b≤m-2) (e : b%2=0)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2))
    (mid : ∀ t,b<t → t≤k → P (3*a+t))
    (h : ∀ t,1≤t → t≤m → (P (3*a+(k+t)) ↔ t≠b ∧ t≠m))
    (hi : P (4*a)) (cap : ∀ y,P y → y≤4*a)
    (even : pop (CrestPass.hole a P) 1 (m+1)%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have empty : pop (CrestPass.hole a P) (m+1) (k+1)=0 :=
    pop0 (fun x l u g=>g (mid _ (by omega) (by omega)))
  apply readBoard s.toSize s.e (by omega) f q0 cap (by omega)
  intro r t d p _
  rw [empty] at p
  simp [CrestPass.rim] at p;subst t
  have word (j) (l : 1≤j) (v : j<m) : joint a k P j=mark b j (ink P (3*a+j)) := by
    simp only [joint,mark,Joint.mk.injEq,Nat.add_assoc (3*a) k]
    refine ⟨trivial,onB.mpr (f.haveAt _ (by omega) (by omega)),
      Bool.eq_iff_iff.mpr ?_,onB.mpr (f.haveAt _ (by omega) (by omega))⟩
    rw [onB,h _ l (by omega),decide_eq_true_eq];omega
  have top : joint a k P (3+2*r+3)=Profile.first := by
    rw [d];unfold joint
    rw [Nat.add_assoc (3*a) k,onB.mpr (mid _ (by omega) (by omega)),
      offB.mpr (fun p=>(h m (by omega) (by omega)|>.mp p).2 rfl),
      onB.mpr (f.haveAt (2*a+m) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+m) (by omega) (by omega))];rfl
  have side : joint a k P (3+2*r+2)=solid := by
    rw [word _ (by omega) (by omega),onB.mpr (mid _ (by omega) (by omega))]
    unfold mark;rw [decide_eq_true (by omega : 3+2*r+2≠b)];rfl
  have even' (t) (v : b≤t) (w : t≤m) : charge a P t%2=0 := by
    rw [Rim.popAdd _ (j:=t+1) (by omega) (by omega),pop0 (l:=t+1)
      (by intro z l u p;exact p (mid _ (by omega) (by omega)))] at even
    exact even
  rw [onB.mpr hi,header,top,side,word _ (by omega) (by omega),
    start (d:=charge a P (3+2*r)) _ e l (by omega)
      (fun z=>onB.mpr (mid _ z (by omega))) (by rw [←chargeStep];exact even' _ (by omega) (by omega))]
  exact read l e q1 q2 (fun t h u=>onB.mpr (mid _ h (by omega)))
    (fun _ h u=>even' _ h (by omega)) (fun _ h u=>word _ h (by omega))
#print axioms board
end Torch
end
end Screen.DuoPass.FanFifth
