import SixPackingLeaf
import SixPackingPhysical

namespace CoverForty.SixPacking
open Finset Incidence SmallCore GradedPrice

/-- A table of verified block permutations acts as the identity outside its range. -/
theorem table_actions_good {d : ℕ} (codes : Fin d → ℕ) (table : Array (Block → Block))
    (size : ℕ) (eq : table.size = size) (identity : actionGood codes id)
    (test : ∀ i : Fin size, actionGood codes (table[i.val]?.getD id)) :
    ∀ i : ℕ, actionGood codes (table[i]?.getD id) := by
  intro i
  by_cases hi : i < size
  · exact test ⟨i,hi⟩
  · rw [Array.getElem?_eq_none (show table.size ≤ i by omega)]
    exact identity

/-- Nothing can complete a positive-size singleton selection when both lists are empty. -/
theorem no_empty_packing {d : ℕ} (codes : Fin d → ℕ) {target : ℕ} (positive : 0 < target) :
    ¬ State codes target [] [] := by
  rintro ⟨F,_,_,sub,sz⟩
  have zero : F.card ≤ 0 := by simpa [FivePacking.support] using card_le_card sub
  omega

end CoverForty.SixPacking
