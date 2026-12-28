module

public import Lemma039.Stack

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

def totalStep (P Q : Layout k n) : ℚ :=
  ∑ i, ∑ x, |((Q i x).val:ℚ) - (P i x).val|

theorem raw_growth (P Q : Layout k n) :
    2*raw Q ≤ 2*raw P + ∑ x, ∑ y, |rowDist Q x y - rowDist P x y| := by
  rw [raw_twice,raw_twice,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases h : x = y
  · simp only [ite_eq_left h,zero_add,abs_nonneg]
  · simp only [ite_eq_right h]
    rw [add_comm]
    exact abs_triangle _ _ _

theorem travel_cost (P Q : Layout k n) :
    raw Q ≤ raw P + n * totalStep P Q := by
  let d (x : Fin n) := ∑ i, |((Q i x).val:ℚ) - (P i x).val|
  have point (x y : Fin n) : |rowDist Q x y - rowDist P x y| ≤ d x + d y := by
    unfold rowDist d
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  have sum : (∑ x, ∑ y, (d x + d y)) = 2*n*totalStep P Q := by
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    have sumd : ∑ x, d x = totalStep P Q := sum_comm
    rw [sumd]
    ring
  have h := (sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum (s:=univ) fun y _ => point x y).trans_eq sum
  linarith only [h,raw_growth P Q]

end LatinGrid
