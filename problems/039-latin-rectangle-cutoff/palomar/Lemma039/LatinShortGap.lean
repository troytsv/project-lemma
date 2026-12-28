module

public import Lemma039.Stack
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset LatinGrid

namespace LatinShort
variable {N : ℕ}

def hit (f : Equiv.Perm (Fin N)) (x y z : Fin N) : ℚ :=
  if (f x < f z ∧ f z < f y) ∨ (f y < f z ∧ f z < f x) then 1 else 0

theorem before_sum (f : Equiv.Perm (Fin N)) (x : Fin N) :
    (∑ z, if f z < f x then (1 : ℚ) else 0) = ((f x).val : ℚ) := by
  refine (Equiv.sum_comp f (fun w => if w < f x then (1 : ℚ) else 0)).trans ?_
  rw [sum_boole]
  have h : univ.filter (fun w => w < f x) = Iio (f x) := by
    ext w
    simp
  rw [h, Fin.card_Iio]

private theorem interval_lt (f : Equiv.Perm (Fin N)) {x y : Fin N} (h : f x < f y) :
    (∑ z, hit f x y z) = |((f x).val : ℚ) - (f y).val| - 1 := by
  have part (z : Fin N) :
      (if f z < f y then (1 : ℚ) else 0) =
        (if f z < f x then (1 : ℚ) else 0) + (if z = x then 1 else 0) + hit f x y z := by
    rcases lt_trichotomy (f z) (f x) with hz | hz | hz
    · have hzx : z ≠ x := fun e => hz.ne (congrArg f e)
      have hzy := hz.trans h
      simp [hit, hz, hzx, hzy, not_lt_of_ge hz.le, not_lt_of_ge hzy.le]
    · have e := f.injective hz
      subst z
      simp [hit, h]
    · have hzx : z ≠ x := fun e => hz.ne' (congrArg f e)
      simp [hit, hz, hzx, not_lt_of_ge hz.le]
  have total : ((f y).val : ℚ) = ((f x).val : ℚ) + 1 + ∑ z, hit f x y z := by
    rw [← before_sum f y]
    simp_rw [part, sum_add_distrib]
    rw [before_sum]
    simp
  have hle : ((f x).val : ℚ) ≤ (f y).val := by
    exact_mod_cast (show (f x).val ≤ (f y).val from h.le)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith only [total]

theorem interval_sum (f : Equiv.Perm (Fin N)) {x y : Fin N} (hne : x ≠ y) :
    (∑ z, hit f x y z) = |((f x).val : ℚ) - (f y).val| - 1 := by
  rcases lt_or_gt_of_ne (f.injective.ne hne) with h | h
  · exact interval_lt f h
  · rw [abs_sub_comm, ← interval_lt f h]
    refine sum_congr rfl ?_
    intro z _
    simp only [hit, or_comm]

end LatinShort
