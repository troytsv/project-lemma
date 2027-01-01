import GCCredit

namespace CriticalJoin.Greedy
open Finset RealPrice Restrict
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U : Finset α} {x : ι → ℝ} {i : ι}

/-- The loss of the chosen column alone is enough. Other IDs vanishing
at the same time have nonnegative prices. -/
theorem cost_drop (law : Scalar) (hv : ∀ j ∈ I, Valid (orig F W j) (x j))
    (hi : i ∈ active I F U) :
    C (orig F W i) (x i) + cost (active I F (U \ F i)) (orig F W) x ≤
      cost (active I F U) (orig F W) x := by
  classical
  have miss : i ∉ active I F (U \ F i) := by
    intro h
    obtain ⟨_, _, ha, hf⟩ := mem_active.mp h
    exact (mem_sdiff.mp ha).2 hf
  have sub : insert i (active I F (U \ F i)) ⊆ active I F U :=
    insert_subset hi (active_mono sdiff_subset)
  unfold cost
  rw [← sum_insert miss (f := fun j => C (orig F W j) (x j))]
  apply sum_le_sum_of_subset_of_nonneg sub
  intro j hj _
  exact le_trans (by norm_num : (0 : ℝ) ≤ 2) (law _ _ (hv j (mem_active.mp hj).1)).2.1.le

private theorem cut_size (U A : Finset α) :
    ((U \ A).card : ℝ) + ((A ∩ U).card : ℝ) = (U.card : ℝ) := by
  rw [inter_comm]
  exact_mod_cast card_sdiff_add_card_inter U A

/-- Every tied maximum among the positive rates works. No order on IDs is needed. -/
theorem greedy_step (law : Scalar) (hx : ExactLoad I F W x)
    (hv : ∀ j ∈ I, Valid (orig F W j) (x j)) (hw : U ⊆ W)
    (hi : i ∈ whole I F W U) (hr : 0 < rate (orig F W i) (x i))
    (top : ∀ j ∈ whole I F W U, rate (orig F W j) (x j) ≤ rate (orig F W i) (x i)) :
    21 + balance I F W x (U \ F i) ≤ balance I F W x U := by
  have eq : F i ∩ U = F i ∩ W := by
    exact Subset.antisymm (inter_subset_inter_left hw)
      (subset_inter inter_subset_left (mem_filter.mp hi).2)
  have size := cut_size U (F i)
  rw [eq] at size
  change ((U \ F i).card : ℝ) + (orig F W i : ℝ) = (U.card : ℝ) at size
  have spent := newly_blocked hx hv hi hr top
  have pay := (law _ _ (hv i (mem_filter.mp hi).1)).2.2 hr
  have drop := cost_drop law hv (whole_active hv hi)
  unfold balance
  unfold C at drop
  linarith only [spent, pay, drop, size]

/-- After the positive-rate phase, an arbitrary trace on at least four
surviving labels pays directly. It need not include all its original labels. -/
theorem cleanup_step (law : Scalar) (hv : ∀ j ∈ I, Valid (orig F W j) (x j))
    (zero : rebate I F W x U = 0) (hi : i ∈ active I F U) (big : 4 ≤ (F i ∩ U).card) :
    21 + balance I F W x (U \ F i) < balance I F W x U := by
  have size : (4 : ℝ) ≤ ((F i ∩ U).card : ℝ) := by exact_mod_cast big
  have pos := (law _ _ (hv i (mem_active.mp hi).1)).2.1
  have next := rebate_nonneg (U := U \ F i) law hv
  unfold balance
  linarith only [size, pos, next, zero, cut_size U (F i), cost_drop law hv hi]

/-- Either the trace instance is ready, or one column removes at least
one point and finances the next round. -/
theorem step_or_done (law : Scalar) (hx : ExactLoad I F W x)
    (hv : ∀ j ∈ I, Valid (orig F W j) (x j)) (hw : U ⊆ W) :
    (rebate I F W x U = 0 ∧ ∀ j ∈ active I F U, (F j ∩ U).card ≤ 3) ∨
    ∃ i ∈ active I F U, 21 + balance I F W x (U \ F i) ≤ balance I F W x U := by
  classical
  by_cases good : ∃ j ∈ whole I F W U, 0 < rate (orig F W j) (x j)
  · obtain ⟨j, hj, hjp⟩ := good
    obtain ⟨a, ha, top⟩ := exists_max_image (whole I F W U)
      (fun b => rate (orig F W b) (x b)) ⟨j, hj⟩
    exact .inr ⟨a, whole_active hv ha,
      greedy_step law hx hv hw ha (lt_of_lt_of_le hjp (top j hj)) top⟩
  have zero : rebate I F W x U = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have he := (law _ _ (hv j (mem_filter.mp hj).1)).1
    have hn : rate (orig F W j) (x j) ≤ 0 := le_of_not_gt fun h => good ⟨j, hj, h⟩
    exact (congrArg (x j * ·) (le_antisymm hn he)).trans (mul_zero _)
  by_cases big : ∃ j ∈ active I F U, 4 ≤ (F j ∩ U).card
  · obtain ⟨j, hj, sz⟩ := big
    exact .inr ⟨j, hj, (cleanup_step law hv zero hj sz).le⟩
  exact .inl ⟨zero, fun j hj => Nat.le_of_not_lt fun h => big ⟨j, hj, h⟩⟩

end CriticalJoin.Greedy
