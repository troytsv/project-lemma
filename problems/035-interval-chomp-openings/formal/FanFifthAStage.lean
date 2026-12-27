import FanFifthASolo
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Window
structure Slab (a c k m j : Nat) (P : Board) : Prop extends Desk a c 1 P where
  l : 4≤j
  u : j<m
  miss : ∀ z, 4*a+2≤z → z≤4*a+4 → ¬P z
  ys : ∀ z,4*a+k+3≤z → z<5*a → (P z ↔ 4*a+k+4≤z ∧ z<5*a-1 ∧ z≠4*a+k+j)
end Window
namespace Window
variable (s : Bounds a c k m) (h : Slab a c k m j P)
include s h

theorem Slab.countFrom (b:3≤i) (u:i<m) :
    pop P (4*a+k+i+1) (5*a) + (if i<j then 1 else 0)=m-1-i := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.l;have :=h.u
  rw [show 5*a=5*a-1+1 by omega,grow _ (by omega),bit0 (show ¬P (5*a-1)
    from fun p=>by have :=(h.ys _ (by omega) (by omega)).mp p;omega),Nat.add_zero]
  have pts(z) (l:4*a+k+i+1≤z) (u:z<5*a-1) : P z ↔ z≠4*a+k+j := by
    rw [h.ys _ (by omega) (by omega)];omega
  split
  · have :=puncture (by omega : 4*a+k+i+1≤4*a+k+j) (by omega : 4*a+k+j<5*a-1) pts
    omega
  rw [popfull (by intro z l u;exact (pts _ l u).mpr (by omega))];omega

theorem Slab.late : pop P (4*a+k+3) (5*a)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e; have :=h.l; have :=h.countFrom s (i:=3) (by omega) (by omega)
  rw [ite_eq_left (by omega : 3<j)] at this
  rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
    pop0 (by intro z l u p;have :=(h.ys z l (by omega)).mp p;omega)]
  omega

theorem Slab.cover (x) (l:4*a+3≤x) (p:P x) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have u:=h.stop _ p
  have e:=h.late s
  have d:=h.even;rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega)] at d
  have move (x y) (l:4*a+3≤x) (v:x<4*a+k+3) (px:P x) (w:4*a+k+3≤y) (py:P y) :
      Answer a c P x y := by
    have t:=h.stop _ py
    refine ⟨px,⟨py,by unfold D;omega⟩,oneLoss s.toSize s.e s.l s.w (FifthHigh.one s (leaves s))
      (h.toDesk.pair s.toSize px py l (by omega) (by omega)) (.inr ?_)⟩
    have :=popDrop (Q:=duo a c P x y) w t py (by
      intro z l u;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    omega
  by_cases v:x<4*a+k+3
  · obtain ⟨y,w,_,py⟩:=popPoint (P:=P) (l:=4*a+k+3) (r:=5*a) (by omega)
    exact (move x y l v p w py).reject
  obtain ⟨y,w,b,py⟩:=popPoint (P:=P) (l:=4*a+3) (r:=4*a+k+3) (by omega)
  exact ((move y x w b py (by omega) p).flip (by unfold D;omega)).reject

theorem Slab.edge : ¬goodAt a c off P (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=h.l;have :=h.u
  let i:=if j=4 then 5 else 4
  have r : i=4 ∨ i=5 := by unfold i;split <;> omega
  have t:=h.countFrom s (i:=i) (by omega) (by omega)
  have e:pop P (4*a+k+i+1) (5*a)%2=0 := by
    by_cases b:j=4
    · rw [show i=5 by simp [i,b],ite_eq_right (by omega : ¬5<j)] at t
      rw [show i=5 by simp [i,b]];omega
    rw [show i=4 by simp [i,b],ite_eq_left (by omega : 4<j)] at t
    rw [show i=4 by simp [i,b]];omega
  let R:=duo a c P (4*a+1) (3*a+i)
  have f:Room a c (3*a) P:=⟨h.f.toReady,fun z l u=>h.f.haveAt _ l (by omega)⟩
  have cap (z) (p:R z) (l:4*a≤z) : 4*a+k+i<z ∧ z<5*a := by
    have :=h.stop _ p.1.1;have :=p.2;have :=p.1.2;unfold D at *
    by_cases a0:z=4*a
    · subst z;have :=(h.small 0 (by omega)).mp p.1.1;omega
    by_cases b:4*a+2≤z ∧ z≤4*a+4
    · exact False.elim (h.miss _ b.1 b.2 p.1.1)
    omega
  refine Answer.reject (y:=3*a+i) ⟨(h.small 1 (by omega)).mpr rfl,
     ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,Solo.loss (P:=R) (i:=i) s
     ⟨holdDuo s f (by omega) (by omega),r,?_,cap,?_⟩⟩
  · intro z l;unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
    pop0 (by intro z l u p;have :=cap _ p l;omega),
    popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega))]
  simpa only [Nat.zero_add] using e
end Window
end Ends
end
end Screen.DuoPass.FanFifth
