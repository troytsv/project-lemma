module

public import Lemma027.Proof
public import Lemma027.Padded
public import Lemma027.Literal

@[expose] public section

namespace SmallSeven

/-- The empty layout is closed. No premise about the output of a search is needed. -/
theorem impossible : ¬ Possible 23 15 := exclusion proof

theorem limit (v : ℕ) : Possible v 15 ↔ v ≤ 22 := by
  constructor
  · intro H
    by_cases hv : 23 ≤ v
    · exact False.elim (impossible (fewerPoints H hv))
    omega
  exact fun hv => fewerPoints (moreBlocks at22 (by decide : 13 ≤ 15)) hv

theorem plateau (b v : ℕ) (lo : 13 ≤ b) (hi : b ≤ 15) :
    Possible v b ↔ v ≤ 22 :=
  ⟨fun H => (limit v).mp (moreBlocks H hi), fun hv => fewerPoints (moreBlocks at22 lo) hv⟩

theorem atTwentyThree (b : ℕ) : Possible 23 b ↔ 16 ≤ b := by
  constructor
  · intro H
    by_cases hb : b ≤ 15
    · exact False.elim (impossible (moreBlocks H hb))
    omega
  exact moreBlocks at23

theorem atTwentyTwo (b : ℕ) : Possible 22 b ↔ 13 ≤ b := by
  constructor
  · rintro ⟨_,h⟩
    exact Machine.needThirteen (toMatrix h)
  exact moreBlocks at22

-- The witnesses also satisfy the ordinary uniform, distinct-block convention.
theorem full23 :
    ∃ B : Fin 16 → Finset (Fin 23), (∀ i, (B i).card = 7) ∧
      (∀ i j, i ≠ j → B i ≠ B j) ∧ ∀ x y, x ≠ y → ∃ j, x ∈ B j ∧ y ∈ B j := by
  refine ⟨a23, ?_, ?_, ?_⟩ <;> decide +kernel

theorem full22 :
    ∃ B : Fin 13 → Finset (Fin 22), (∀ i, (B i).card = 7) ∧
      (∀ i j, i ≠ j → B i ≠ B j) ∧ ∀ x y, x ≠ y → ∃ j, x ∈ B j ∧ y ∈ B j := by
  refine ⟨a22, ?_, ?_, ?_⟩ <;> decide +kernel

end SmallSeven
