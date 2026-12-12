import Mills018.Completion.Band27

open Finset
namespace Mills018.Threshold.End27

/-- Padding blocks to the prescribed size costs no new block.
An enlargement preserves every pair already on the old block. -/
theorem historical_exclusion {v k : ℕ} (fits : k ≤ v) (prior :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15) : ¬ Admits k v := by
  rintro ⟨b,few,B,size,cover⟩
  have enough : k ≤ Fintype.card (Fin v) := by simpa using fits
  choose B' larger exactSize using fun i => (B i).exists_superset_card_eq (size i) enough
  have upper : 15 ≤ b := by
    refine prior.2 ⟨B',exactSize,?_⟩
    intro x y ne
    obtain ⟨i,hx,hy⟩ := cover x y ne
    exact ⟨i,larger i hx,larger i hy⟩
  omega

/-- The hypotheses are the two published covering numbers in the
exact-block convention. Neither is taken as a Lean postulate. -/
theorem least_from_covering_numbers
    (five : IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 16), (∀ i, (B i).card = 5) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15)
    (six : IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 19), (∀ i, (B i).card = 6) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15) :
    IsLeast {K : ℕ | ∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)} 6 :=
  least_cutoff (historical_exclusion (by decide) five) (historical_exclusion (by decide) six)

end Mills018.Threshold.End27
