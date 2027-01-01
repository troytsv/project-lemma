import ThresholdCases
import PairEndCases

/-! The terminal graphs arise from the two packings on the same eight labels. -/
namespace SimpleLeave.EightLabels
open Finset

private theorem link_at_zero {P F : Family ℕ} (data : Input P 3)
    (n : load P root = 5) (size : F.card = 6)
    (fit : ∀ T ∈ F, T ⊆ points ∧ T.card = 3 ∧ load P T = 0 ∧ 0 ∈ T) :
    star (uncovered points 3 P) 0 = F := by
  have eq := residual_identity data.1 data.2.1 (by decide : 3 ≤ (4 : ℕ))
    (by decide : root ⊆ points) (by decide : root.card ≤ 3)
  rw [n, show root.card = 1 by decide, show points.card = 8 by decide] at eq
  have six : load (uncovered points 3 P) root = 6 := by
    rw [show ((4 : ℕ) - 1).choose (3 - 1) = 3 by decide,
        show ((8 : ℕ) - 1).choose (3 - 1) = 21 by decide] at eq
    omega
  have count : (star (uncovered points 3 P) 0).card = 6 := by
    simpa only [star, load, root, singleton_subset_iff] using six
  symm
  apply eq_of_subset_of_card_le _ (count.trans size.symm).le
  intro T ht
  obtain ⟨sub, card, zero, hit⟩ := fit T ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub, card⟩, zero⟩, hit⟩

theorem two_graphs :
    star (uncovered points 3 good) 0 = PairEndCases.triangles ∧
    star (uncovered points 3 bad) 0 = PairEndCases.sixCycle := by
  exact ⟨link_at_zero three_pass.1 (by decide) (by decide) (by decide),
    link_at_zero three_fail.1 (by decide) (by decide) (by decide)⟩

theorem two_answers (b : Bool) :
    (follows points 1 ∅ 4 (uncovered points 3 good) b ↔ b = true) ∧
    (follows points 1 ∅ 4 (uncovered points 3 bad) b ↔ b = false) := by
  have eqn (P : Family ℕ) (h : Input P 3) :
      follows points 1 ∅ 4 (uncovered points 3 P) b ↔
      (b = true ↔ ∃ D, Retains points 3 4 P D) := by
    have vol : (P.card + 3) * (4 : ℕ).choose 3 = points.card.choose 3 := by
      rw [h.2.2]
      decide
    exact Threshold.steiner_path points 1 4 P (by decide) h.1 h.2.1 vol
      (fun i _ hi => admissible i hi) b
  rw [eqn good three_pass.1, eqn bad three_fail.1]
  have yes : ∃ D, Retains points 3 4 good D := ⟨full, three_pass.2.2.1⟩
  have no := three_fail.2.2
  cases b <;> simp [yes, no]

end SimpleLeave.EightLabels
