import DuoPassJCore
import CoastPassXOdd
import ZeroPassNorth
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

structure Foam (a c k m j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  cap : ∀ z, P z → z≤4*a ∨ (4*a+k+(j+1)≤z ∧ z<5*a)
  frame : Frame a k m j P
  arc : Arc a k m j P
  ev : pop P (4*a+k+3) (5*a)%2=0

theorem Foam.holes (s : Bounds a c k m) (h : Foam a c k m j P) :
    pop (CrestPass.hole a P) 1 (a+1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.frame.lower;have :=h.frame.upper;have :=h.frame.odd
  let F:=CrestPass.hole a P
  have low : pop F 1 3=1 := by
    rw [grow _ (by omega),bit0 (show ¬F 2 from fun g=>g h.frame.q2),grow _ (by omega),
      bit1 (show F 1 from h.q1),pop0 (by intro z l u;omega)]
  have left := pairedCount F 3 ((j-3)/2) (by
    intro z l;unfold F CrestPass.hole;rw [←Nat.add_assoc (3*a) (3+2*z)]
    exact not_congr (h.frame.lo _ (by omega) (by omega) (by omega) (by omega)))
  have right := pairedCount F (j+2) ((m-j-1)/2) (by
    intro z l;unfold F CrestPass.hole;rw [←Nat.add_assoc (3*a) (j+2+2*z)]
    exact not_congr (h.frame.lo _ (by omega) (by omega) (by omega) (by omega)))
  have top :=pairedCount F (k+4) ((m-2)/2) (by
    intro z l;unfold F CrestPass.hole
    rw [Nat.add_assoc k,←Nat.add_assoc (3*a) (k+(4+2*z)),←Nat.add_assoc (3*a) k]
    exact not_congr (h.frame.hi _ (by omega) (by omega) (by omega)))
  rw [show 3+2*((j-3)/2)=j by omega] at left
  rw [show (j+2)+2*((m-j-1)/2)=m+1 by omega] at right
  rw [show k+4+2*((m-2)/2)=a+1 by omega] at top
  change pop F 1 (a+1)%2=0
  rw [Rim.popAdd _ (by omega : 1≤3) (by omega),low,
      Rim.popAdd _ (by omega : 3≤j+2) (by omega),
      Rim.popAdd _ (by omega : j+2≤m+1) (by omega),
      Rim.popAdd _ (by omega : m+1≤k+4) (by omega),
      pop0 (l:=m+1) (by intro z l u g;exact g (h.frame.mid _ (by omega) (by omega))),
      grow _ (by omega : 3≤j+1),bit0 (show ¬F (j+1) from fun p=>p h.frame.nextP),
      grow _ (by omega : 3≤j),bit1 (show F j from h.frame.miss)]
  omega

#print axioms Foam.holes
end
end Screen.DuoPass.Y.Jump
