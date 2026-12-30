import CCCommonResult
import GCDefs
import PriceScalar
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CriticalJoin.Greedy.EndDebit
open Finset RealPrice Restrict Restrict.Common
set_option autoImplicit false

universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W U S D : Finset α} {x : ι → ℝ}

/-- Costs retain the tag from W. Only the coefficient counts the trace on U. -/
noncomputable def debit (F : ι → Finset α) (W U : Finset α) (x : ι → ℝ) (i : ι) : ℝ :=
  (3 - ((F i ∩ U).card : ℝ)) * C (orig F W i) (x i)

theorem nonneg (h : Traces I F W x U) {i : ι} (hi : i ∈ active I F U) :
    0 ≤ debit F W U x i := by
  obtain ⟨v, _, _, hi3⟩ := h.2.2.2.2.2 i hi
  have h3 : ((F i ∩ U).card : ℝ) ≤ 3 := by exact_mod_cast hi3
  exact mul_nonneg (sub_nonneg.mpr h3) (le_trans (by norm_num : (0 : ℝ) ≤ 2) (basic v).1.le)

theorem small_debit (h : Traces I F W x U) {i : ι} (hi : i ∈ active I F U)
    (small : (F i ∩ U).card ≠ 3) : 16 * x i ≤ debit F W U x i := by
  obtain ⟨v, _, _, hi3⟩ := h.2.2.2.2.2 i hi
  have h2 : ((F i ∩ U).card : ℝ) ≤ 2 := by
    exact_mod_cast (show (F i ∩ U).card ≤ 2 by omega)
  have hc := basic v
  unfold debit
  exact hc.2.trans (le_mul_of_one_le_left (le_trans (by norm_num : (0 : ℝ) ≤ 2) hc.1.le)
    (by linarith only [h2]))

/-- Restrict the sum to the original IDs active on the smaller set. -/
theorem point (h : Traces I F W x U) (sub : S ⊆ U) {a : α} (ha : a ∈ S) :
    (∑ i ∈ active I F S, if a ∈ F i then x i else 0) = 1 := by
  refine Eq.trans (Finset.sum_subset (active_mono sub) ?_) (h.2.2.2.1 a (sub ha))
  intro i hi hn
  exact ite_eq_right (fun hf => hn (mem_active.mpr ⟨(mem_active.mp hi).1,a,ha,hf⟩))

theorem point_cap (h : Traces I F W x U) (sub : S ⊆ U) {a : α} (ha : a ∈ U) :
    (∑ i ∈ active I F S, if a ∈ F i then x i else 0) ≤ 1 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (active_mono sub) ?_)
    (h.2.2.2.1 a ha).le
  intro i hi _
  split
  · exact (h.2.2.2.2.2 i hi).1.2.2.1.le
  · exact le_rfl

theorem side_load (h : Traces I F W x U) (sub : S ⊆ U) :
    (∑ i ∈ active I F S, ((F i ∩ S).card : ℝ) * x i) = (S.card : ℝ) := by
  calc
    _ = ∑ a ∈ S, ∑ i ∈ active I F S, if a ∈ F i then x i else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, inter_comm S]
    _ = ∑ _a ∈ S, (1 : ℝ) := sum_congr rfl (fun _ ha => point h sub ha)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end CriticalJoin.Greedy.EndDebit
