module

public import Lemma031.Spectrum78

@[expose] public section

/-- For k ≥ 13, fifteen blocks of capacity k suffice precisely up to F(k) points, except at k = 26 where the maximum is 86. -/
theorem Lemma031Comparator.thirteen_up :
  ∀ k v : ℕ, 13 ≤ k →
    ((∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔
      v ≤ (if k = 26 then 86 else max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 + 1)))) :=
  @Stars15.Small.from_thirteen

/-- The identity N(k) = F(k) holds for every k ≥ K exactly when K ≥ 27. -/
theorem Lemma031Comparator.first_tail :
  ∀ K : ℕ, (∀ k : ℕ, K ≤ k → ∀ v : ℕ,
    (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔
      v ≤ max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 + 1))) ↔ 27 ≤ K :=
  @Stars15.Small.least_start

/-- Assuming the two exclusions at (40, 12) and (23, 7), the same corrected formula holds for every k ≥ 2, and N(0) = N(1) = 1. -/
theorem Lemma031Comparator.small_inputs :
  ¬ (∃ B : Fin 15 → Finset (Fin 40), (∀ i, (B i).card ≤ 12) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
  ¬ (∃ B : Fin 15 → Finset (Fin 23), (∀ i, (B i).card ≤ 7) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
  ∀ k v : ℕ, (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔
      v ≤ (if k < 2 then 1 else if k = 26 then 86 else max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 +
    1))) :=
  @Stars15.Small.complete
