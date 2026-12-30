import GCMeet
import Mathlib.Algebra.BigOperators.Ring.Finset
import CCActive

namespace CriticalJoin.Greedy
open Finset RealPrice Restrict
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U : Finset α} {x : ι → ℝ} {i : ι}

/-- Columns which still contain every one of their original labels. -/
def whole (I : Finset ι) (F : ι → Finset α) (W U : Finset α) : Finset ι :=
  I.filter fun j => F j ∩ W ⊆ U

noncomputable def rebate (I : Finset ι) (F : ι → Finset α) (W : Finset α)
    (x : ι → ℝ) (U : Finset α) : ℝ :=
  ∑ j ∈ whole I F W U, x j * rate (orig F W j) (x j)

noncomputable def balance (I : Finset ι) (F : ι → Finset α) (W : Finset α)
    (x : ι → ℝ) (U : Finset α) : ℝ :=
  19 * (U.card : ℝ) / 4 + cost (active I F U) (orig F W) x - rebate I F W x U

theorem first_balance (hv : ∀ j ∈ I, Valid (orig F W j) (x j)) :
    balance I F W x W =
      19 * (W.card : ℝ) / 4 + ∑ j ∈ I, B (orig F W j) (x j) := by
  have hw : whole I F W W = I := filter_true_of_mem fun _ _ => inter_subset_right
  have ha : active I F W = I := by
    change (I.filter fun j => (F j ∩ W).Nonempty) = I
    exact filter_true_of_mem fun j hj => card_pos.mp (hv j hj).1
  unfold balance rebate cost
  rw [hw, ha, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => add_sub_cancel_right _ _

theorem whole_active (hv : ∀ j ∈ I, Valid (orig F W j) (x j))
    (hi : i ∈ whole I F W U) : i ∈ active I F U := by
  obtain ⟨hi, sub⟩ := mem_filter.mp hi
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (F i ∩ W).card from (hv i hi).1)
  exact mem_active.mpr ⟨hi, a, sub ha, (mem_inter.mp ha).1⟩

theorem rebate_nonneg (law : Scalar) (hv : ∀ j ∈ I, Valid (orig F W j) (x j)) :
    0 ≤ rebate I F W x U := by
  refine sum_nonneg fun j hj => ?_
  have vj := hv j (mem_filter.mp hj).1
  exact mul_nonneg vj.2.2.1.le (law _ _ vj).1

/-- Only columns becoming incomplete at this step lose their rebate. The
chosen ID pays for itself directly. Every other such ID meets its original trace. -/
theorem newly_blocked (hx : ExactLoad I F W x) (hv : ∀ j ∈ I, Valid (orig F W j) (x j))
    (hi : i ∈ whole I F W U) (hr : 0 < rate (orig F W i) (x i))
    (top : ∀ j ∈ whole I F W U, rate (orig F W j) (x j) ≤ rate (orig F W i) (x i)) :
    rebate I F W x U - rebate I F W x (U \ F i) ≤
      x i * rate (orig F W i) (x i) +
        (orig F W i : ℝ) * (1 - x i) * rate (orig F W i) (x i) := by
  classical
  let E := whole I F W U
  let H := whole I F W (U \ F i)
  let N := E \ H
  let f := fun j => x j * rate (orig F W j) (x j)
  have he : H ⊆ E := by
    intro j hj
    obtain ⟨ji, js⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨ji, Subset.trans js sdiff_subset⟩
  have before (j : ι) (hj : j ∈ N) : j ∈ E := (mem_sdiff.mp hj).1
  have old (j : ι) (hj : j ∈ N) : j ∈ I := (mem_filter.mp (before j hj)).1
  have ii : i ∈ I := (mem_filter.mp hi).1
  have lost : i ∈ N := by
    refine mem_sdiff.mpr ⟨hi, fun h => ?_⟩
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (F i ∩ W).card from (hv i ii).1)
    exact (mem_sdiff.mp ((mem_filter.mp h).2 ha)).2 (mem_inter.mp ha).1
  have touches (j : ι) (hj : j ∈ N.erase i) : ∃ a ∈ F i ∩ W, a ∈ F j := by
    have jn := (mem_erase.mp hj).2
    by_contra missing
    refine (mem_sdiff.mp jn).2 (mem_filter.mpr ⟨old j jn, ?_⟩)
    intro a ha
    refine mem_sdiff.mpr ⟨(mem_filter.mp (before j jn)).2 ha, fun h => ?_⟩
    exact missing ⟨a, mem_inter.mpr ⟨h, (mem_inter.mp ha).2⟩, (mem_inter.mp ha).1⟩
  have mass' := meet_mass hx (fun j hj => (hv j hj).2.2.1.le) ii
    (J := N.erase i) (fun j hj => old j (mem_erase.mp hj).2) (notMem_erase i N) touches
  have diff : rebate I F W x U - rebate I F W x (U \ F i) = ∑ j ∈ N, f j :=
    sub_eq_of_eq_add (sum_sdiff (f := f) he).symm
  rw [diff, ← add_sum_erase _ f lost]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ j ∈ N.erase i, x j * rate (orig F W i) (x i) := by
      refine sum_le_sum fun j hj => ?_
      have h := (mem_erase.mp hj).2
      exact mul_le_mul_of_nonneg_left (top j (before j h)) (hv j (old j h)).2.2.1.le
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right mass' hr.le

end CriticalJoin.Greedy
