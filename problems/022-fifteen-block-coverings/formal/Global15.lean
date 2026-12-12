import Core15

open Finset

namespace Stars15.Model

variable (z : Model)

/-- If every repeating pair spends the full deficit, the only possible
repetitions are the two orders of a single pair of distinct fours. -/
private theorem saturated_pairs
    (pos : ∀ p ∈ z.F, 0 < z.w p) (nn : ∀ p ∈ z.F, 0 ≤ 5-z.w p)
    (bd : z.D z.F ≤ 5)
    (sat : ∀ p ∈ z.F, ∀ q ∈ z.F, 0 < extra p q → z.w p + z.w q ≤ 5) :
    ordered z.F ≤ 4 := by
  by_cases hit : ∃ p ∈ z.F, ∃ q ∈ z.F, 0 < extra p q
  · obtain ⟨p,hp,q,hq,hpos⟩ := hit
    have hne : p ≠ q := by
      intro h
      simp [extra,h] at hpos
    let B : Family := {p,q}
    have hsub : B ⊆ z.F := by simp [B,insert_subset_iff,hp,hq]
    have full (r : Edge) (hr : r ∈ z.F) (hout : r ∉ B) : 5 ≤ z.w r := by
      have sub : insert r B ⊆ z.F := insert_subset hr hsub
      have bound : (∑ u ∈ insert r B, (5-z.w u)) ≤ z.D z.F :=
        sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => nn u hu)
      rw [sum_insert hout, show B = {p,q} by rfl, sum_pair hne] at bound
      linarith only [sat p hp q hq hpos, bound, bd]
    have no_extra (i : Edge) (hi : i ∈ z.F) (j : Edge) (hj : j ∈ z.F)
        (hout : i ∉ B ∨ j ∉ B) : extra i j = 0 := by
      by_contra h
      have cost := sat i hi j hj (Nat.pos_of_ne_zero h)
      rcases hout with ho | ho
      · linarith only [full i hi ho, pos j hj, cost]
      · linarith only [full j hj ho, pos i hi, cost]
    have eq : ordered B = ordered z.F := by
      calc
        _ = ∑ i ∈ B, ∑ j ∈ z.F, extra i j := by
          apply sum_congr rfl
          intro i hi
          exact sum_subset hsub fun j hj ho => no_extra i (hsub hi) j hj (Or.inr ho)
        _ = _ := by
          apply sum_subset hsub
          intro i hi ho
          exact sum_eq_zero fun j hj => no_extra i hi j hj (Or.inl ho)
    have h3 : (p ∩ q).card ≤ 3 := by
      by_contra! h
      have hp4 : p.card = 4 := (mem_filter.mp hp).2
      have hq4 : q.card = 4 := (mem_filter.mp hq).2
      have h1 : p ∩ q = p := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : p ∩ q = q := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (h1.symm.trans h2)
    rw [← eq]
    simp only [B,ordered,sum_pair hne,extra,ite_true,ite_eq_right hne,
      ite_eq_right hne.symm,inter_comm q p]
    omega
  · push Not at hit
    have hz : ordered z.F = 0 := sum_eq_zero fun p hp =>
      sum_eq_zero fun q hq => Nat.eq_zero_of_le_zero (hit p hp q hq)
    omega

theorem global_bound (pos : ∀ p ∈ z.F, 0 < z.w p) (nn : ∀ p ∈ z.F, 0 ≤ 5-z.w p)
    (bd : z.D z.F ≤ 5)
    (pay : z.repeatCost z.F + z.highCost z.F ≤ 3 * z.D z.F) :
    ordered z.F ≤ 5 ∧ (5:ℝ) * ordered z.F + 2 * z.highCost z.F ≤ 6 * z.D z.F := by
  let gap (p q : Edge) := (extra p q : ℝ) * z.w p +
    (extra p q : ℝ) * z.w q - 5 * (extra p q : ℝ)
  have nonneg (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.F) : 0 ≤ gap p q := by
    by_cases he : p = q
    · simp [gap,extra,he]
    have sub : ({p,q} : Family) ⊆ z.F := by simp [insert_subset_iff,hp,hq]
    have bound : (∑ u ∈ ({p,q} : Family), (5-z.w u)) ≤ z.D z.F :=
      sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => nn u hu)
    rw [sum_pair he] at bound
    have hcost : 0 ≤ z.w p + z.w q - 5 := by linarith only [bound,bd]
    dsimp only [gap]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (extra p q)) hcost]
  have flip : (∑ p ∈ z.F, ∑ q ∈ z.F, (extra p q : ℝ) * z.w p) = z.repeatCost z.F := by
    rw [sum_comm, repeatCost]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    by_cases h : p = q
    · subst q; rfl
    · simp only [extra,ite_eq_right h,ite_eq_right (Ne.symm h),inter_comm q p]
  have total : (∑ p ∈ z.F, ∑ q ∈ z.F, gap p q) =
      2 * z.repeatCost z.F - 5 * (ordered z.F : ℝ) := by
    simp only [gap, sum_sub_distrib, sum_add_distrib, flip, ordered, Nat.cast_sum, mul_sum]
    rw [two_mul,repeatCost]
  have hr (p : Edge) (hp : p ∈ z.F) : 0 ≤ ∑ q ∈ z.F, gap p q :=
    sum_nonneg (nonneg p hp)
  have high : 0 ≤ z.highCost z.F := sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)
  constructor
  · by_contra! h
    have h6 : (6 : ℝ) ≤ ordered z.F := by exact_mod_cast h
    have sat (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.F)
        (he : 0 < extra p q) : z.w p + z.w q ≤ 5 := by
      have hs : gap p q ≤ ∑ i ∈ z.F, ∑ j ∈ z.F, gap i j :=
        (single_le_sum (nonneg p hp) hq).trans (single_le_sum hr hp)
      have hz : gap p q ≤ 0 := by linarith only [hs,total,high,h6,pay,bd]
      by_contra! bad
      have hpos : (0 : ℝ) < extra p q := by exact_mod_cast he
      dsimp only [gap] at hz
      linarith only [hz,mul_pos hpos (sub_pos.mpr bad)]
    have h4 := z.saturated_pairs pos nn bd sat
    omega
  · linarith only [total,sum_nonneg hr,pay]

end Stars15.Model
