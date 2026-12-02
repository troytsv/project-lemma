import CutKernel

namespace Design16.CutKernel.Audit
open Finset

def score (a b : ℕ) : ℤ :=
  if a = 0 ∧ b = 0 then 176
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 21
  else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then -8
  else if (a = 0 ∧ b = 7) ∨ (a = 7 ∧ b = 0) then -78
  else if a = 1 ∧ b = 1 then -12
  else if (a = 1 ∧ b = 6) ∨ (a = 6 ∧ b = 1) then 5
  else 0

private theorem score_agrees (a b : ℕ) (ha : a ≤ 7) (hb : b ≤ 7) :
    score a b = orientedWeight a b := by
  interval_cases a <;> interval_cases b <;> decide

theorem literal_pair (B C : Finset (Fin 16)) (hB : B.card = 7) (hC : C.card = 7)
    (hne : B ≠ C) :
    (∑ S ∈ (Finset.univ : Finset (Fin 16)).powersetCard 8, score (S ∩ B).card (S ∩ C).card) =
      668 - 308 * ((B ∩ C).card : ℤ) + 68 * ((B ∩ C).card.choose 2 : ℤ) -
        12 * ((B ∩ C).card.choose 3 : ℤ) := by
  calc
    _ = pairKernel B C := by
      unfold pairKernel
      apply sum_congr rfl
      intro S _
      apply score_agrees
      · exact hB ▸ card_le_card inter_subset_right
      · exact hC ▸ card_le_card inter_subset_right
    _ = _ := pairKernel_eq B C hB hC hne

#print axioms Design16.CutKernel.four_cell_count
#print axioms Design16.CutKernel.pairKernel_eq
#print axioms Design16.CutKernel.Audit.literal_pair
end Design16.CutKernel.Audit
