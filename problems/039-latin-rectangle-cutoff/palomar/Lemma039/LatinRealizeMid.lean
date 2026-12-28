module

public import Lemma039.LatinRealizeSort

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

variable {n : ℕ}

def ballot (f : Fin n → ℝ) (c : Bool) (x y : Fin n) : ℝ := by
  classical
  exact (if precedes f c y x then 1 else 0) + (if y = x then 1/2 else 0)

theorem pos_vote (f : Fin n → ℝ) (c : Bool) (x : Fin n) :
    pos (layout f c) x = ∑ y, ballot f c x y := by
  classical
  simp only [pos, layout_val, ballot, initial, sum_add_distrib]
  rw [sum_ite_eq', ite_eq_left (mem_univ x), ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem double_credit (f : Fin n → ℝ) (x y : Fin n) :
    ballot f false x y + ballot f true x y = 2*credit (f y) (f x) := by
  classical
  by_cases h : f y = f x
  · rcases lt_trichotomy y x with e|e|e
    · norm_num [ballot, precedes, credit, h, e, ne_of_lt e, not_lt_of_ge e.le]
    · subst y
      norm_num [ballot, precedes, credit]
    · norm_num [ballot, precedes, credit, h, e, ne_of_gt e, not_lt_of_ge e.le]
  · have e : y ≠ x := fun h' => h (by rw [h'])
    simp only [ballot, precedes, credit, h, e, false_and, or_false, ite_false, add_zero]
    ring

theorem pos_sum (f : Fin n → ℝ) (x : Fin n) :
    pos (layout f false) x + pos (layout f true) x = 2*mass f x := by
  rw [pos_vote,pos_vote, ← sum_add_distrib, mass, mul_sum]
  exact sum_congr rfl fun y _ => double_credit f x y

theorem ballot_bound (f : Fin n → ℝ) (c : Bool) (x y : Fin n) :
    |ballot f c x y - credit (f y) (f x)| ≤
      ((if f y = f x then (1:ℝ) else 0) - (if y = x then 1 else 0))/2 := by
  classical
  by_cases e : y = x
  · subst y
    norm_num [ballot, precedes, credit]
  by_cases h : f y = f x
  · simp only [ballot, precedes, credit, h, e, lt_self_iff_false, ite_true, ite_false,
      false_or, true_and]
    split <;> split <;> norm_num
  · simp [ballot, precedes, credit, h, e]

theorem pos_bound (f : Fin n → ℝ) (c : Bool) (x : Fin n) :
    |pos (layout f c) x - mass f x| ≤ (tieSize f x-1)/2 := by
  rw [pos_vote, mass, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun y _ => ballot_bound f c x y)).trans_eq ?_)
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib]
  rw [sum_ite_eq', ite_eq_left (mem_univ x), ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

end LatinRealize
