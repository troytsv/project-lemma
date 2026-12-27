import CrestPassRail
import TiltNestPool
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



structure Garden (a c k m b g h t : Nat) (P : Board) : Prop where
  l : 3≤g
  ge : g+2≤h
  le : h≤t
  top : t≤m-2
  hE : h%2=0
  tE : t%2=0
  gO : g%2=1
  width : b=1 ∨ b=3
  clear : b+2≤g
  f : Ready a c P
  d : ∀ z,z<a → (P (2*a+z) ↔ z≤k+t)
  q : ∀ z,z≤k → (P (3*a+z) ↔ z=0 ∨ b<z ∧ z≠g)
  hh : ∀ z,1≤z → z≤h → (P (3*a+k+z) ↔ z<h)
  dark : ∀ z,t<z → z≤m → ¬P (3*a+k+z)
  pair : ∀ z,h<z → z≤t → z%2=0 → (P (3*a+k+z) ↔ P (3*a+k+(z-1)))
  cap : ∀ z,P z → 4*a≤z → 4*a+k+g<z ∧ z<4*a+k+h
  ev : ys a k P%2=0

variable (u : Garden a c k m b g h t P)
include u
theorem Garden.zeroQ : P (3*a) := (u.q 0 (Nat.zero_le _)).mpr (.inl rfl)
theorem Garden.highQ (j) (l : g<j) (y : j≤k) : P (3*a+j) :=
  (u.q _ y).mpr (.inr (by have :=u.clear;omega))

theorem Garden.noQ (s : Bounds a c k m) : ¬P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rw [u.q _ (by omega)];have :=u.width;omega

theorem Garden.weight (j) (l : g≤j) (y : j≤k) : lo a P j%2=0 := by
  have :=u.clear;have :=u.width
  unfold lo
  rw [Rim.popAdd _ (j:=b+1) (by omega) (by omega),
    popfull (by intro z l y;unfold CrestPass.hole;rw [u.q _ (by omega)];omega),
    popSingle (by omega : b+1≤g) (by omega)
      (by unfold CrestPass.hole;rw [u.q _ (by omega)];omega)
      (by intro z i p w;unfold CrestPass.hole at w;rw [u.q _ (by omega)] at w;omega)]
  omega


end Croft
end
end Screen.DuoPass.FifthHigh

