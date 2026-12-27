module

public import Proof.SquareExact

@[expose] public section
namespace Thin
open Zebra

def pathLength (r n : ℕ) :=
  let b := 2*(r+1)*n
  if n=3*r+1 then (if r%2=1 then b-r+1 else b-2*r+1)
  else if n=3*r+2 then b-1
  else if n=3*r+3 then (if six r then b else b-1)
  else b

def cycleLength (r n : ℕ) :=
  let b := 2*(r+1)*n
  if n=3*r+1 then (if r%2=1 then b-r-1 else b-2*r-2) else b-2

variable {r n : ℕ}

theorem square_values (hr : 3≤r) :
    pathLength r (3*r+1)=Square.limitAt r false ∧
    cycleLength r (3*r+1)=Square.limitAt r true := by
  have large := Nat.mul_le_mul_right (3*r+1) (show 4≤2*(r+1) by omega)
  simp only [pathLength,cycleLength,Square.limitAt,Square.quota,ite_true,
    Bool.false_eq_true,ite_false]
  split <;> omega

theorem rect_values (hn : 3*r+1<n) :
    pathLength r n=rectanglePath r n ∧ cycleLength r n=2*(r+1)*n-2 := by
  simp only [pathLength,cycleLength,rectanglePath,threshold,ite_eq_right (show n≠3*r+1 by omega)]
  refine ⟨?_,trivial⟩
  split_ifs <;> first | rfl | omega

/-- Order of the two sides is immaterial. Counts include every visited
square once, with free endpoints and, for the cycle, a closing jump. -/
theorem uniform (hr : 3≤r) (hn : 3*r+1≤n) :
    exactAt r (3*r+1) n (pathLength r n) (cycleLength r n) ∧
    exactAt r n (3*r+1) (pathLength r n) (cycleLength r n) := by
  suffices e : exactAt r (3*r+1) n (pathLength r n) (cycleLength r n) from ⟨e,e.swap⟩
  rcases hn.eq_or_lt with h|h
  · subst n
    rw [(square_values hr).1,(square_values hr).2]
    exact Gem.exact_square hr
  rw [(rect_values h).1,(rect_values h).2]
  exact nonsquare hr h

theorem cycle_threshold (hr : 3≤r) (hn : 3*r+1≤n) :
    ClosedAt r (3*r+1) n (2*(r+1)*n-2) ↔ 3*r+2≤n := by
  refine ⟨fun h => ?_,fun w => rectangle_cycle hr (by omega)⟩
  have j := (uniform hr hn).1.2.2 _ h
  by_contra e
  have eq : n=3*r+1 := by omega
  have big := Nat.mul_le_mul_right n (show 4≤2*(r+1) by omega)
  simp only [cycleLength,ite_eq_left eq] at j
  split at j <;> omega

theorem full_width (hr : 3≤r) (hn : 3*r+1≤n) :
    OpenAt r (3*r+1) n (2*(r+1)*n) ↔ threshold r≤n := by
  rcases hn.eq_or_lt with h|h
  · subst n
    have big := Nat.mul_le_mul_right (3*r+1) (show 4≤2*(r+1) by omega)
    constructor
    · intro b
      have a := (uniform hr (le_refl (3*r+1))).1.1.2 _ b
      simp only [pathLength,ite_true] at a
      split at a <;> omega
    unfold threshold
    split <;> omega
  exact full_nonsquare hr h

end Thin
