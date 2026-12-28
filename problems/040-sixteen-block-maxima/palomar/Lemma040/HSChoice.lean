module

public import Lemma040.S16Masks
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false

private theorem choose_heaviest {α : Type} [DecidableEq α] (A : Finset α) (w : α → ℝ)
    (n : ℕ) (h : n ≤ A.card) :
    ∃ F ⊆ A, F.card = n ∧ ∀ S ∈ F, ∀ T ∈ A, T ∉ F → w T ≤ w S := by
  induction n with
  | zero => exact ⟨∅, empty_subset A, card_empty, by simp⟩
  | succ n ih =>
    obtain ⟨F, hsub, hsize, hord⟩ := ih (Nat.le_of_succ_le h)
    have hlt : F.card < A.card := by rw [hsize]; exact h
    obtain ⟨a, ha, hmax⟩ := exists_max_image (A \ F) w (sdiff_nonempty_of_card_lt_card hlt)
    obtain ⟨haA, haF⟩ := mem_sdiff.mp ha
    refine ⟨insert a F, insert_subset haA hsub, ?_, ?_⟩
    · rw [card_insert_of_notMem haF, hsize]
    · intro S hS T hT hout
      have hTF : T ∉ F := fun ht => hout (mem_insert_of_mem ht)
      rcases mem_insert.mp hS with rfl | hSF
      · exact hmax T (mem_sdiff.mpr ⟨hT, hTF⟩)
      · exact hord S hSF T hT hTF

/-- Equal weights may occur on both sides of the cutoff. -/
theorem choose_six {α : Type} [DecidableEq α] (A : Finset α) (w : α → ℝ) (h : 6 ≤ A.card) :
    ∃ (F : Finset α) (x : ℝ), F ⊆ A ∧ F.card = 6 ∧ (∃ S ∈ F, w S = x) ∧
      (∀ S ∈ F, x ≤ w S) ∧ (∀ S ∈ A, S ∉ F → w S ≤ x) := by
  obtain ⟨F, hsub, hsize, hord⟩ := choose_heaviest A w 6 h
  have hne : F.Nonempty := card_pos.mp (by rw [hsize]; decide)
  obtain ⟨a, ha, hmin⟩ := exists_min_image F w hne
  exact ⟨F, w a, hsub, hsize, ⟨a, ha, rfl⟩, hmin, hord a ha⟩

end Heavy16
