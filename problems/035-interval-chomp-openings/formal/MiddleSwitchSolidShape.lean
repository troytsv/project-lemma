import MiddleSwitchBare
import CoastPassXMatch
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

structure Field (a c k n j x y : Nat) (P : Board) : Prop where
  small : 4≤j
  large : j≤n-3
  f : Room a c (3*a) P
  cap : ∀ z,P z→z<4*a+j
  row : ∀ t,t≤a→(P (3*a+t) ↔ t≠j ∧ t≠k+n ∧ t≠x ∧ t≠y)
  shape : (j<x ∧ x≤k+n-2 ∧ x≠n ∧ y=n ∧ (x<n → x%2=0 ∨ x=n-1)) ∨
      (x=n ∧ y=n-1) ∨ (j<x ∧ x<n-1 ∧ x%2=1 ∧ y=k+x+1)
  ev : pop P (4*a+1) (4*a+j)%2=0
open Narrow
variable (h : Bounds a c k n) (g : Field a c k n j x y P)
include h g

theorem Field.evenQ : even a P := by
  have :=h.sum;have :=h.offset;have :=h.l;have :=h.w
  have :=g.small;have :=g.large;have :=g.shape
  have r := popDrop (l:=1) (r:=a+1) (x:=j) (P:=CrestPass.hole a P)
    (Q:=fun t=>t=k+n ∨ t=x ∨ t=y) (by omega) (by omega)
    (by unfold CrestPass.hole;rw [g.row _ (by omega)];omega)
    (by intro t l u;unfold CrestPass.hole;rw [g.row _ (by omega)];omega)
  have s := popDrop (l:=1) (r:=a+1) (x:=k+n) (P:=fun t=>t=k+n ∨ t=x ∨ t=y)
    (Q:=fun t=>t=x ∨ t=y) (by omega) (by omega) (.inl rfl)
    (by intro t l u;omega)
  have t := popDrop (l:=1) (r:=a+1) (x:=x) (P:=fun t=>t=x ∨ t=y)
    (Q:=fun t=>t=y) (by omega) (by omega) (.inl rfl)
    (by intro t l u;omega)
  have z := popSingle (l:=1) (r:=a+1) (x:=y) (P:=fun t=>t=y) (by omega) (by omega) rfl
    (by intro z l u e;exact e)
  unfold Narrow.even
  omega

theorem Field.free : ∃ i, n<i ∧ i≤k ∧ P (3*a+i) := by
  have :=h.sum;have :=h.offset;have :=h.l;have :=h.w
  have :=g.small;have :=g.large;have :=g.shape
  by_cases e : x=n+1
  · exact ⟨n+2,by omega,by omega,(g.row _ (by omega)).mpr (by omega)⟩
  exact ⟨n+1,by omega,by omega,(g.row _ (by omega)).mpr (by omega)⟩

theorem Field.lower (b : t≤3*a) : ¬goodAt a c off P t := by
  have :=h.sum;have :=h.offset;have :=h.l;have :=h.w
  have :=g.small;have :=g.large;have :=g.shape
  have p : P (3*a) := (g.row 0 (by omega)).mpr (by omega)
  exact localLow h g.f p ((g.row _ (by omega)).mpr (by omega)) (g.free h)
    (fun z r=>by have :=g.cap z r;omega) (g.evenQ h) t b

#print axioms Field.lower
end
end Screen.Coast.Shear

