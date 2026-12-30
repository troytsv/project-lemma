import UniformCover

/-!
V and E list the actual vertices and edge IDs. Count only the trace on V.
No decidability or finiteness of either ambient type is required.
-/
namespace CriticalJoin.Uniform
open Finset Greedy
open scoped Classical
set_option autoImplicit false
universe u v

theorem transversal {α : Type u} {ι : Type v}
    (V : Finset α) (E : Finset ι) (A : ι → Finset α)
    {k : ℕ} (hk : 1 ≤ k) (wide : ∀ i ∈ E, k ≤ (V.filter fun p => p ∈ A i).card) :
    ∃ S ⊆ V, (∀ i ∈ E, ∃ p ∈ S, p ∈ A i) ∧
      (∀ T ⊆ V, (∀ i ∈ E, ∃ p ∈ T, p ∈ A i) → S.card ≤ T.card) ∧
      21 * k * S.card ≤ 20 * V.card + 4 * k * E.card ∧
      ((∀ p ∈ V, (E.filter fun i => p ∈ A i).card ≤ 4) →
        7 * k * S.card ≤ 12 * V.card) := by
  let F : α → Finset ι := fun p => E.filter (fun i => p ∈ A i)
  let x : α → ℝ := fun _ => 1 / k
  have pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have nn : ∀ p ∈ V, 0 ≤ x p := fun _ _ => div_nonneg zero_le_one pos.le
  have load : ∀ i ∈ E, 1 ≤ ∑ p ∈ V, if i ∈ F p then x p else 0 := by
    intro i hi
    have eq : V.filter (fun p => i ∈ F p) = V.filter (fun p => p ∈ A i) := by
      ext p
      simp only [F, mem_filter, hi, true_and]
    rw [← sum_filter, eq]
    change 1 ≤ ∑ _p ∈ V.filter (fun p => p ∈ A i), (1 : ℝ) / k
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ pos, one_mul]
    exact Nat.cast_le.mpr (wide i hi)
  have total : (∑ p ∈ V, x p) * (k : ℝ) = V.card := by
    change (∑ _p ∈ V, (1 : ℝ) / k) * k = V.card
    rw [sum_const, nsmul_eq_mul, mul_assoc, div_mul_cancel₀ _ pos.ne', mul_one]
  obtain ⟨S, sub, hit, _, opt, bill⟩ := original21 nn load
  refine ⟨S, sub, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, hp, h⟩ := hit i hi
    exact ⟨p, hp, (mem_filter.mp h).2⟩
  · intro T inc ht
    apply opt T inc
    intro i hi
    obtain ⟨p, hp, h⟩ := ht i hi
    exact ⟨p, hp, mem_filter.mpr ⟨hi, h⟩⟩
  · have bound : 21 * (k : ℝ) * S.card ≤ 20 * V.card + 4 * k * E.card := by
      have b := mul_le_mul_of_nonneg_right bill pos.le
      rw [add_mul, mul_assoc (20 : ℝ), total] at b
      linarith only [b]
    exact_mod_cast bound
  · intro degree
    have small : ∀ p ∈ V, (F p ∩ E).card ≤ 4 :=
      fun p hp => (card_le_card inter_subset_left).trans (degree p hp)
    have c := count_mass nn load small
    norm_num only [Nat.cast_ofNat] at c
    have bound : 7 * (k : ℝ) * S.card ≤ 12 * V.card := by
      have d := mul_le_mul_of_nonneg_right c pos.le
      have b := mul_le_mul_of_nonneg_right bill pos.le
      rw [mul_assoc (4 : ℝ), total] at d
      rw [add_mul, mul_assoc (20 : ℝ), total] at b
      linarith only [b, d]
    exact_mod_cast bound

/-- Ordinary indexed edges entirely in V. The same minimizer satisfies both bounds. -/
theorem degree_four {α : Type u} {ι : Type v}
    (V : Finset α) (E : Finset ι) (A : ι → Finset α)
    {k : ℕ} (hk : 1 ≤ k)
    (edges : ∀ i ∈ E, A i ⊆ V ∧ k ≤ (A i).card)
    (degree : ∀ p ∈ V, (E.filter fun i => p ∈ A i).card ≤ 4) :
    ∃ S ⊆ V, (∀ i ∈ E, ∃ p ∈ S, p ∈ A i) ∧
      (∀ T ⊆ V, (∀ i ∈ E, ∃ p ∈ T, p ∈ A i) → S.card ≤ T.card) ∧
      21 * k * S.card ≤ 20 * V.card + 4 * k * E.card ∧
      7 * k * S.card ≤ 12 * V.card := by
  have wide : ∀ i ∈ E, k ≤ (V.filter fun p => p ∈ A i).card := by
    intro i hi
    apply (edges i hi).2.trans
    exact card_le_card fun p hp => mem_filter.mpr ⟨(edges i hi).1 hp, hp⟩
  obtain ⟨S, sub, hit, opt, bill, tight⟩ := transversal V E A hk wide
  exact ⟨S, sub, hit, opt, bill, tight degree⟩

end CriticalJoin.Uniform
