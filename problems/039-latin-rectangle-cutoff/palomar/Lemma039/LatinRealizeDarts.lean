module

public import Lemma039.LatinRealizeBase
public import Lemma039.Stack
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

open LatinGrid Finset

namespace LatinRealize

variable {k n : ℕ}

def darts (n : ℕ) := univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)

theorem darts_sum (f : Fin n → Fin n → ℝ) :
    (∑ e ∈ darts n, f e.1 e.2) = ∑ x, ∑ y, if x = y then 0 else f x y := by
  rw [darts, sum_filter, Fintype.sum_prod_type]
  simp only [ne_eq, ite_not]

theorem darts_count (n : ℕ) : (darts n).card = 2 * n.choose 2 := by
  have h : darts n = (univ : Finset (Fin n)).offDiag := by
    ext e
    simp [darts]
  rw [h, offDiag_card, card_univ, Fintype.card_fin]
  have c := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.factorial_two, Nat.descFactorial_succ n 1, Nat.descFactorial_one,
    Nat.mul_comm (n - 1), Nat.mul_sub, Nat.mul_one] at c
  exact c

theorem raw_sum (P : Layout k n) :
    2 * (raw P : ℝ) =
      ∑ e ∈ darts n, |(∑ r, gap (P r) e.1 e.2) - ((k : ℝ) * (n + 1) / 3)| := by
  rw [darts_sum (fun x y => |(∑ r, gap (P r) x y) - ((k : ℝ) * (n + 1) / 3)|)]
  have h := congrArg (fun q : ℚ => (q : ℝ)) (raw_twice P)
  simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum] at h
  refine h.trans ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, rowDist, distanceTarget, gap, pos, add_sub_add_right_eq_sub]

end LatinRealize
