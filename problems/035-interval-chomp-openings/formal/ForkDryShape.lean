import ForkDryOdd
import CrossRimDone
import CrestPassForkMoreSafe
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


structure Dry (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  lo : 3≤i
  hi : i≤m
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠i)
  one : P (4*a+1)
  cap : ∀ z, P z → 4*a+1<z → (4*a+3≤z ∧ z<4*a+i) ∨ (4*a+k+i<z ∧ z<5*a)
  left : pop P (4*a+1) (4*a+i)%2=1
  right : ys a k P%2=1

theorem Dry.countQ (s : Bounds a c k m) (h : Dry a c k m i P) : hs a P=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  unfold hs
  rw [popSingle (x:=i) (by omega) (by omega) (by rw [CrestPass.hole,h.q _ (by omega)];omega)
    (by intro j l v p;rw [CrestPass.hole,h.q _ (by omega)] at p;omega)]

theorem Dry.countX (s : Bounds a c k m) (h : Dry a c k m i P) :
    pop P (4*a+1) (4*a+m+1)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),pop0 (l:=4*a+i) (by
    intro x l u p;have :=h.cap _ p (by omega);omega),Nat.add_zero];exact h.left

theorem Dry.removeX (s : Bounds a c k m) (h : Dry a c k m i P) (l : 4*a<x) (u : x<4*a+i)
    (p : P x) : Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  let R:=duo a c P x (3*a+(m+1))
  have t : cut a c P x (3*a+(m+1)):=⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have q (j) (l : j≤a) : R (3*a+j) ↔ j≠i ∧ j≠m+1 := by
    unfold R;rw [duo_eq,h.q j l];unfold Gone D;omega
  have cap (y) (p : R y) : y≤4*a ∨ 4*a+1≤y ∧ y≤4*a+m := by
    have :=h.cap _ p.1.1;have :=p.2;unfold D at this;omega
  refine ⟨p,t,Narrow.xMatch (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ((q _ (by omega)).mpr (by omega)) ?_ cap ?_ ?_ ?_⟩
  · rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k m,q _ (by omega),q _ (by omega)];omega
  · have d:=popDrop (Q:=R) (by omega : 4*a+1≤x) (by omega : x<4*a+m+1) p (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=h.countX s;omega
  · change hs a (cut a c (cut a c P x) (3*a+(m+1)))%2=0
    rw [Dawn.dual s t (by omega) (by omega),FifthHigh.extra l,h.countQ s]
  rw [popSingle (x:=m+1) (by omega) (by omega) (by rw [CrestPass.hole,q _ (by omega)];omega)
    (by intro j l v p;rw [CrestPass.hole,q _ (by omega)] at p;omega)];omega

theorem Dry.removeY (s : Bounds a c k m) (h : Dry a c k m i P) (l : 4*a+k<x)
    (p : P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  have := h.cap _ p (by omega)
  let R:=duo a c P (3*a+1) x
  refine ⟨(h.q _ (by omega)).mpr (by omega),⟨p,by unfold D;omega⟩,
    Cross.RimRow.loss (P:=R) (i:=i) s ⟨kept s.toSize h.f (by omega) (by omega),
      by omega,h.hi,?_,?_,?_⟩⟩
  · intro j u;unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  · intro z t;have :=h.cap _ t.1.1;have :=t.1.2;unfold D at this;omega
  have d:=popDrop (Q:=R) (by omega : 4*a+k+i+1≤x) (by omega : x<5*a+1) p (by
    intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
  have b:=h.right;unfold ys at b
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
    pop0 (r:=4*a+k+i+1) (by intro z l u p;have :=h.cap _ p (by omega);omega)] at b
  rw [grow P (by omega),bit0 (by intro p;have :=h.cap _ p (by omega);omega)] at d
  omega

#print axioms Dry.removeX
#print axioms Dry.removeY
end
end Screen.DuoPass.Middle
