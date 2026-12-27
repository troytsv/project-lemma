import CrestPassDawnHead
import CoastPassXMatch
import CoastPassBothEven
import ZeroPassLift
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Fork
open Dawn


def xs (a i : Nat) (P : Board) := pop P (4*a+1) (4*a+i)
def upper (a k m i : Nat) (P : Board) := ∀ x, P x → 4*a≤x →
  (4*a<x ∧ x<4*a+i ∧ x≠4*a+2) ∨ (4*a+k+i<x ∧ x<4*a+k+m)

structure Forked (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  lo : 4≤i
  hi : i≤m
  q : ∀ t, t<a → (P (3*a+t) ↔ t≠i ∧ t≠k+m)
  cap : upper a k m i P
  one : P (4*a+1)
  oddX : xs a i P%2=1
  oddY : ys a k P%2=1

theorem Forked.leftOdd (s : Bounds a c k m) (h : Forked a c k m i P) :
    pop P (4*a+1) (4*a+m+1)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.hi;have :=h.lo
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),pop0 (l:=4*a+i) (by
    intro x l u p;have :=h.cap _ p (by omega);omega),Nat.add_zero];exact h.oddX

theorem Forked.odd (s : Bounds a c k m) (h : Forked a c k m i P) : hs a P%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.hi;have :=h.lo
  unfold hs
  rw [grow _ (by omega),bit1 (show hole a P a by intro p;have :=h.cap _ p (by omega);omega),
    Incline.double (i:=i) (x:=k+m) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro t l u;rw [CrestPass.hole,h.q _ u];omega)]

theorem Forked.yes (s : Bounds a c k m) (h : Forked a c k m i P) (l : 4*a<x) (u : x<4*a+i)
    (p : P x) : Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.hi;have :=h.lo
  let R:=duo a c P x (3*a+(m+1))
  have t : cut a c P x (3*a+(m+1)):=⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have q (j) (l : j<a) : R (3*a+j) ↔ j≠i ∧ j≠k+m ∧ j≠m+1 := by
    unfold R;rw [duo_eq,h.q j l];unfold Gone D;omega
  have cap (y) (p : R y) : y≤4*a ∨ 4*a+1≤y ∧ y≤4*a+m := by
    have :=h.cap _ p.1.1;have :=p.2;unfold D at this;omega
  have no : ¬R (4*a):=by intro p;have :=h.cap _ p.1.1 (by omega);omega
  refine ⟨p,t,Narrow.xMatch (P:=R) s (kept s.toSize h.f (by omega) (by omega))
    ⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ((q _ (by omega)).mpr (by omega)) (iff_of_false no ?_) cap ?_ ?_ ?_⟩
  · rw [Nat.add_assoc,q _ (by omega)];omega
  · have d:=popDrop (Q:=R) (by omega : 4*a+1≤x) (by omega : x<4*a+m+1) p (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    have :=h.leftOdd s;omega
  · change hs a (cut a c (cut a c P x) (3*a+(m+1)))%2=0
    rw [dual s t (by omega) (by omega),extra l];have :=h.odd s;omega
  exact maxTwo (i:=m+1) (j:=m+1) (by intro z l u p;rw [CrestPass.hole,q _ (by omega)] at p;omega)

#print axioms Forked.yes
end Fork

end
end Screen.DuoPass.FifthHigh
