import MiddleSwitchBareRows
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000


theorem aboveN (w : Rows f k n i j x y) (hi : j≤n-3)
    (kn : n+3≤k) (mn : 3+2*m+3=n) (nx : n<x) (xx : x≤k+n-2)
    (yn : y=n) (r : (s,if x≤k then 1 else 0) ∈ rim) :
    inside f ⟨true,true,true⟩ m (header m f s)=1 := by
  have :=w.ij; have :=w.li
  rw [header,
      w.pairAt (t:=3+2*m+3) (by omega) (by omega) (by omega) (by omega),
      w.solidAt (t:=3+2*m+2) (by omega) (by omega) (by omega) (by omega)]
  by_cases h : x≤k
  · rw [ite_eq_left h] at r
    rw [
      w.solidAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega)]
    apply plainTop m (w.center (b:=n) (by omega) (by omega) (by omega) (by omega)
      (by intro v l u; omega)) (by omega)
    rw [show tally n (3+2*m)=0 from ite_eq_right (by omega)]
    rcases starts' r with rfl|rfl <;> decide +kernel
  rw [ite_eq_right h] at r
  rw [starts r]
  apply plainTop m (w.center (b:=x-k) (by omega) (by omega) (by omega) (by omega)
      (by intro v l u; omega)) (by omega)
  by_cases z : x=k+n-2
  · rw [
      w.firstAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega),show tally (x-k) (3+2*m)=0 from ite_eq_right (by omega)]
    decide +kernel
  rw [
      w.solidAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega),show tally (x-k) (3+2*m)=1 from ite_eq_left (by omega)]
  decide +kernel

theorem nearN (w : Rows f k n i j x y) (hi : j≤n-3)
    (kn : n+3≤k) (mn : 3+2*m+3=n) (xy : x=n-1 ∧ y=n ∨ x=n ∧ y=n-1)
    (r : (s,0) ∈ rim) :
    inside f ⟨true,true,true⟩ m (header m f s)=1 := by
  have :=w.ij; have :=w.li
  rw [header,starts r,
      w.pairAt (t:=3+2*m+3) (by omega) (by omega) (by omega) (by omega),
      w.behindHAt (t:=3+2*m+2) (by omega) (by omega) (by omega) (by omega),
      w.solidAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega)]
  apply plainTop m (w.center (b:=n) (by omega) (by omega) (by omega) (by omega)
    (by intro v l u; omega)) (by omega)
  rw [show tally n (3+2*m)=0 from ite_eq_right (by omega)]
  decide +kernel

#print axioms aboveN
#print axioms nearN
end
end Screen.Coast.Shear

