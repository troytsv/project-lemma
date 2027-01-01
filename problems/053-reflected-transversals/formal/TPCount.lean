import GCDefs
import PriceLoad

/-! The incidence count on the original active IDs. The price is fixed on W;
the multiplicity in the count is the current number of labels hit in U. -/
namespace CriticalJoin.Greedy
open Finset Restrict RealPrice
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ} {U : Finset α}

theorem Traces.point_price (h : Traces I F W x U) {a : α} (ha : a ∈ U) :
    69/4 ≤ cost ((active I F U).filter fun i => a ∈ F i) (orig F W) x := by
  apply unit_cost
  · intro i hi
    have vi := (h.2.2.2.2.2 i (mem_filter.mp hi).1).1
    exact ⟨vi, vi.1⟩
  · rw [mass, sum_filter]
    exact h.2.2.2.1 a ha

theorem incidence_count (J : Finset ι) (G : ι → Finset α) (T : Finset α) (z : ι → ℝ) :
    (∑ a ∈ T, ∑ i ∈ J.filter (fun i => a ∈ G i), z i) =
    ∑ i ∈ J, ((G i ∩ T).card : ℝ) * z i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  have subsets : T.filter (fun a => a ∈ G i) = G i ∩ T := by
    ext a
    simp only [mem_filter, mem_inter, and_comm]
  rw [← sum_filter, subsets, sum_const, nsmul_eq_mul]

theorem Traces.incident_total (h : Traces I F W x U) :
    69/4 * (U.card : ℝ) ≤
      ∑ i ∈ active I F U, ((F i ∩ U).card : ℝ) * C (orig F W i) (x i) := by
  rw [← incidence_count (active I F U) F U (fun i => C (orig F W i) (x i))]
  have hs : (∑ _ ∈ U, (69/4 : ℝ)) ≤
      ∑ a ∈ U, ∑ i ∈ (active I F U).filter (fun i => a ∈ F i), C (orig F W i) (x i) :=
    sum_le_sum (fun _ ha => h.point_price ha)
  rw [sum_const, nsmul_eq_mul, mul_comm] at hs
  exact hs

theorem Traces.defect_le (h : Traces I F W x U) :
    (∑ i ∈ active I F U, (3 - ((F i ∩ U).card : ℝ)) * C (orig F W i) (x i)) ≤
      3 * (cost (active I F U) (orig F W) x - 23 * (U.card : ℝ) / 4) := by
  have count (J : Finset ι) (d z : ι → ℝ)
      (hi : 69/4 * (U.card : ℝ) ≤ ∑ i ∈ J, d i * z i) :
      (∑ i ∈ J, (3 - d i) * z i) ≤
        3 * ((∑ i ∈ J, z i) - 23 * (U.card : ℝ) / 4) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    linarith only [hi]
  exact count (active I F U) (fun i => ((F i ∩ U).card : ℝ))
    (fun i => C (orig F W i) (x i)) h.incident_total

theorem Traces.price_nonneg (h : Traces I F W x U) :
    0 ≤ cost (active I F U) (orig F W) x - 23 * (U.card : ℝ) / 4 := by
  have z : 0 ≤ ∑ i ∈ active I F U, (3 - ((F i ∩ U).card : ℝ)) * C (orig F W i) (x i) := by
    refine sum_nonneg ?_
    intro i hi
    obtain ⟨vi,_,_,ci⟩ := h.2.2.2.2.2 i hi
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ci))
      (le_trans (by norm_num : (0:ℝ) ≤ 2) (basic vi).1.le)
  exact nonneg_of_mul_nonneg_right (z.trans h.defect_le) (by norm_num : (0:ℝ) < 3)

lemma Traces.by_max_size (h : Traces I F W x U) (k : ℕ)
    (mx : ∀ i ∈ active I F U, (F i ∩ U).card ≤ k) :
    69/4 * (U.card : ℝ) ≤ (k : ℝ) * cost (active I F U) (orig F W) x := by
  refine h.incident_total.trans ?_
  rw [cost, mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have vi := (h.2.2.2.2.2 i hi).1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mx i hi)
    (le_trans (by norm_num : (0:ℝ) ≤ 2) (basic vi).1.le)

end CriticalJoin.Greedy
