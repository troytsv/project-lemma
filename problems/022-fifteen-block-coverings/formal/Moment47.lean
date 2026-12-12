import Local47
import Transfer47

open Finset
namespace Stars15.Wide

variable (z : Wide)

theorem all_fours : ∀ p ∈ z.F, p.card = 4 := fun _ hp => z.size_F hp
theorem four_hits : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
  fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)

theorem local_lost (x : Site) (h : deg z.F x = 4) :
    13 ≤ 2*z.D (star z.F x) + 5*(lost z.F x:ℝ) := by
  by_cases l : lost z.F x = 0
  · by_contra! lt
    have price := z.pay_slack x
    have total := z.high_load x
    have hg := z.high_lower x 2 (by omega)
    norm_num [h,l] at price total hg lt
    have r := z.repeat_at_least x (by linarith) 0 (by omega)
    norm_num at r
    linarith [z.lo,z.slack_nonneg x]
  · have h1 : (1:ℝ) ≤ lost z.F x := by exact_mod_cast (show 1 ≤ lost z.F x by omega)
    linarith [z.four_local x h]

/-- Small deficit forces six degree-four sites and at most two ordered
extra meetings, too few to pay for all six stars. -/
theorem eleven_floor (t : 11 ≤ z.F.card) : 53/8 ≤ z.D z.F := by
  by_contra! lt
  let B := univ.filter (fun x => deg z.F x = 4)
  have b4 (x : Site) (hx : x ∈ B) : deg z.F x = 4 := (mem_filter.mp hx).2
  have budget : 4 * (B.card:ℝ) ≤ 4*z.D z.F := by
    calc
      _ = ∑ _x ∈ B, (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, z.D (star z.F x) := sum_le_sum fun x hx => z.four_local x (b4 x hx)
      _ ≤ ∑ x, z.D (star z.F x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B) fun x _ _ => z.petal_deficit x
      _ = _ := z.total_deficit
  have bound : B.card < 7 := by
    exact_mod_cast (show (B.card : ℝ) < 7 by linarith)
  have point (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3 * deg z.F x + (if deg z.F x = 4 then 4 else 0) := by
    have h : deg z.F x ≤ 4 := by
      by_contra! more
      linarith [z.from_five x more,z.local_le x]
    generalize deg z.F x = n at h ⊢
    interval_cases n <;> decide
  have moments := sum_le_sum point
  rw [ordered_eq _ z.all_fours z.four_hits,sum_add_distrib,← mul_sum,sum_deg _ z.all_fours,
    ← sum_filter,sum_const,smul_eq_mul] at moments
  have excess : 22 + ordered z.F ≤ B.card * 4 := by
    unfold B
    nlinarith
  have both := small_lost z.F (by omega)
  have few : (∑ x, (lost z.F x:ℝ)) ≤ 2 := by
    exact_mod_cast (show (∑ x, lost z.F x) ≤ 2 by omega)
  have cost : 13 * (B.card:ℝ) ≤ 2*(4*z.D z.F) + 5*(∑ x, (lost z.F x:ℝ)) := by
    rw [← z.total_deficit, mul_sum, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ B, (13:ℝ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, (2*z.D (star z.F x) + 5*(lost z.F x:ℝ)) :=
        sum_le_sum fun x hx => z.local_lost x (b4 x hx)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ B)
        fun x _ _ => add_nonneg (mul_nonneg (by norm_num) (z.petal_deficit x)) (by positivity)
  have six : B.card = 6 := by omega
  norm_num [six] at cost
  linarith

theorem count_floor : 9 ≤ z.F.card := by
  by_contra! lt
  have t : (z.F.card:ℝ) ≤ 8 := by exact_mod_cast (show z.F.card ≤ 8 by omega)
  linarith [z.accounting,z.lo,z.balance,z.delta_nonneg,z.d_nonneg,z.S_nonneg,z.P_nonneg]

theorem nine_rule (t : z.F.card = 9) : Envelope.Nine z.s := by
  have a := z.accounting
  norm_num [t] at a
  have small : z.D z.F ≤ 15/4 := by
    linarith [z.lo,z.balance,z.delta_nonneg,z.S_nonneg,z.P_nonneg]
  have low (x : Site) : deg z.F x ≤ 3 := by
    by_contra! lt
    linarith [z.from_four x lt,z.local_le x]
  have mo := sum_le_sum (s := univ) (fun x _ => Nat.mul_le_mul_right (deg z.F x) (low x))
  rw [ordered_eq _ z.all_fours z.four_hits,← mul_sum,sum_deg _ z.all_fours,t] at mo
  have zero : ordered z.F = 0 := by omega
  refine ⟨z.F,filter_subset _ _,t,z.all_fours,?_⟩
  intro p hp q hq ne
  have c := card_pos.mpr (z.four_hits p hp q hq)
  have u : extra p q ≤ ∑ r ∈ z.F, extra p r := single_le_sum (fun _ _ => Nat.zero_le _) hq
  have v : (∑ r ∈ z.F, extra p r) ≤ ordered z.F :=
    single_le_sum (f := fun a => ∑ r ∈ z.F, extra a r) (fun _ _ => Nat.zero_le _) hp
  rw [extra,ite_eq_right ne] at u
  omega

end Stars15.Wide
