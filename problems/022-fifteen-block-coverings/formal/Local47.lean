import Slack47

open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem petal_deficit (x : Site) : 0 ≤ z.D (star z.F x) :=
  sum_nonneg fun p hp => z.deficit p (mem_filter.mp hp).1

theorem total_deficit : (∑ x, z.D (star z.F x)) = 4 * z.D z.F := by
  simp only [D,star,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,z.size_F hp]
  norm_num

theorem repeat_at_least (x : Site) (small : z.D (star z.F x) ≤ 10)
    (n : ℕ) (h : n ≤ lost z.F x) :
    (10-z.D (star z.F x))*(n:ℝ) ≤ z.repeatCost (star z.F x) :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (sub_nonneg.mpr small)).trans
    (z.local_repeat x z.deficit small).1

theorem four_local (x : Site) (h : deg z.F x = 4) :
    4 ≤ z.D (star z.F x) := by
  by_contra! lt
  have slack := z.slack_nonneg x
  have price := z.pay_slack x
  have total := z.high_load x
  norm_num [h] at price total
  have rp := z.repeat_at_least x (by linarith)
  rcases (show lost z.F x = 0 ∨ lost z.F x = 1 ∨ 2 ≤ lost z.F x by omega) with a|a|a
  · have hg := z.high_lower x 2 (by omega)
    have r := rp 0 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have hg := z.high_lower x 1 (by omega)
    have r := rp 1 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have r := rp 2 a
    norm_num at r
    linarith [z.high_nonneg (star z.F x)]

theorem five_local (x : Site) (h : deg z.F x = 5) :
    53/8 ≤ z.D (star z.F x) := by
  by_contra! lt
  have slack := z.slack_nonneg x
  have price := z.pay_slack x
  have total := z.high_load x
  norm_num [h] at price total
  have rp := z.repeat_at_least x (by linarith)
  have m := z.min_lost x
  rcases (show lost z.F x = 1 ∨ lost z.F x = 2 ∨ lost z.F x = 3 ∨ 4 ≤ lost z.F x
      by omega) with a|a|a|a
  · have hg := z.high_lower x 4 (by omega)
    have r := rp 1 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have hg := z.high_lower x 3 (by omega)
    have r := rp 2 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have hg := z.high_lower x 2 (by omega)
    have r := rp 3 (by omega)
    norm_num at hg r
    linarith [z.lo]
  · have r := (z.local_repeat x z.deficit (by linarith)).2
    have a' : (4:ℝ) ≤ lost z.F x := by exact_mod_cast a
    linarith [z.high_nonneg (star z.F x)]

theorem load_floor (x : Site) (n : ℕ) (h : n ≤ deg z.F x) :
    5*(n:ℝ)-z.C ≤ z.D (star z.F x) := by
  have non : 0 ≤ load z.G z.w x := sum_nonneg fun p hp => z.hw p (z.high_in (mem_filter.mp hp).1)
  have le : (n:ℝ) ≤ deg z.F x := Nat.cast_le.mpr h
  linarith [z.high_load x,z.slack_nonneg x]

theorem from_five (x : Site) (h : 5 ≤ deg z.F x) :
    53/8 ≤ z.D (star z.F x) := by
  rcases (show deg z.F x = 5 ∨ deg z.F x = 6 ∨ 7 ≤ deg z.F x by omega) with a|a|a
  · exact z.five_local x a
  · linarith [z.at_six x a]
  · have l := z.load_floor x 7 a
    norm_num at l
    linarith [z.up]

theorem from_four (x : Site) (h : 4 ≤ deg z.F x) : 4 ≤ z.D (star z.F x) := by
  rcases h.eq_or_lt with a|a
  · exact z.four_local x a.symm
  · linarith [z.from_five x a]

theorem global_four (t : 10 ≤ z.F.card) : 4 ≤ z.D z.F := by
  obtain ⟨x,h⟩ := z.some_large t
  exact (z.from_four x h).trans (z.local_le x)

end Stars15.Wide
