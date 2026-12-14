module

public import Mills018.Completion.TenLinear

@[expose] public section

open Finset L14 Mills018.Threshold.TenLinear
namespace Mills018.Threshold.End27

/-- Common weight bounds at the normalized density. -/
theorem normalized_four_bounds (s : Finset Edge) (w : Edge → ℝ)
    (hi : Intersecting s) (hw : ∀ p ∈ s, 0 ≤ w p)
    {W : ℝ} (mass : (∑ p ∈ s, w p) = W) (hwgt : 1320 ≤ W) (cap : ∀ i, load s w i ≤ 405) :
    let F := s.filter fun p => p.card = 4
    (∀ p ∈ s, 4 ≤ p.card) ∧ (∀ p ∈ F, w p ≤ 100) ∧ 930 ≤ ∑ p ∈ F, w p := by
  classical
  let F := s.filter fun p => p.card = 4
  have member {p : Edge} (hp : p ∈ F) : p ∈ s ∧ p.card = 4 := mem_filter.mp hp
  have individ := edgeCapacity s w W 405 hi hw mass cap
  have rank (p) (hp : p ∈ s) : 4 ≤ p.card := by
    have hn : p.Nonempty := by simpa using hi p hp p hp
    have hc : (1 : ℝ) ≤ p.card := by exact_mod_cast card_pos.mpr hn
    have pen := mul_nonneg (sub_nonneg.mpr hc) (hw p hp)
    by_contra! h
    have small : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
    linarith [individ p hp]
  have weightMax (p) (hp : p ∈ F) : w p ≤ 100 := by
    obtain ⟨hs,hr⟩ := member hp
    have h := individ p hs
    norm_num [hr] at h
    linarith
  have fourMass : 930 ≤ ∑ p ∈ F, w p := by
    have total := sumLoadsCap s w 405 cap univ
    rw [sumLoadsOn] at total
    norm_num [univ_inter] at total
    have h : (∑ p ∈ s, 5 * w p) ≤
        ∑ p ∈ s, ((p.card:ℝ)*w p + if p.card = 4 then w p else 0) := by
      apply sum_le_sum
      intro p hp
      split_ifs with e
      · rw [e]; push_cast; linarith
      · have large : (5:ℝ) ≤ p.card := by
          exact_mod_cast (show 5 ≤ p.card from by have := rank p hp; omega)
        simpa only [add_zero] using mul_le_mul_of_nonneg_right large (hw p hp)
    rw [← mul_sum, mass, sum_add_distrib, ← sum_filter] at h
    change _ ≤ _ + ∑ p ∈ F, w p at h
    linarith
  exact ⟨rank,weightMax,fourMass⟩

end Mills018.Threshold.End27
