import DuoPassParity
import DuoPassEnds
import DuoPassTip
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

/-- Outcomes required only below 6a. The free parameters are board indices.
The end cases use two fixed positions and a family with one more X absent. -/
structure Rows (a c m : Nat) : Prop where
  base : BareChecks a c m
  ends : ∀ j, j=m-1 ∨ j=m-2 →
    Lower a c m (upon a c (endShape a m j)) (endMove a m j)
  inner : ∀ j, 4≤j → j≤m-2 →
    Lower a c m (upon a c (middle a m j)) (midMove a m j)
  top : ∀ i, slot m i → 4≤i → Lower a c m (upon a c (tip a i)) (tipMove a m i)
  empty : ∀ i, slot m i → 4≤i → Loss a c off (board a c i i 1 i nil nil)
  first : ∀ i j, slot m i → 4≤i → 6*a+i-m≤j → j<6*a-1 →
    Loss a c off (board a c i (j+1-5*a) 0 i (atPt j) nil)
  last : ∀ i, slot m i → 4≤i → Loss a c off (board a c i 2 0 2 (atPt (6*a-1)) nil)

theorem Rows.twoCases (s : Params a c r m) (h : 10≤m) (f : Rows a c m) :
    Two a c m where
  even _ w e := parity s h f.base w e
  edge j q := edge s h q (f.ends j q) f.inner

theorem Rows.nextCases (s : Params a c r m) (f : Rows a c m) :
    Next a c m where
  empty := f.empty
  first := f.first
  one i v u := one s v u (f.top i v u)
  two := f.last

theorem checks (s : Params a c r m) (h : 10≤m) (f : Rows a c m) :
    (∀ Q, Loss a c off (cut a c (seed a c m Q) (4*a+2)) →
      strip r m Q%2=1 ∧ ¬((Q r ∨ Q (r+1)) ∧ Q (r+2) ∧ Q (r+3))) ∧
    (∀ Q i, slot m i → 4≤i → Loss a c off (cut a c (seed a c m Q) (4*a+i)) →
      ¬Q r ∧ Q (r+1) ∧ ¬Q (r+2) ∧ Q (r+3)) :=
  ⟨two s (by omega) (f.twoCases s h),next s (f.nextCases s)⟩

#print axioms Rows.twoCases
#print axioms Rows.nextCases
#print axioms checks

end
end Screen.DuoPass

