module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-- Sixteen indexed blocks of capacity k cover precisely the populations up to this bound.
The blocks can coincide or be empty. For zero or one point the pair condition is vacuous. -/
theorem Lemma040Comparator.threshold :
    ∀ (k v : Nat), 3 ≤ k →
      ((∃ slots : Fin 16 → Finset (Fin v),
          (∀ i : Fin 16, (slots i).card ≤ k) ∧
          ∀ a b : Fin v, a ≠ b → ∃ i : Fin 16, a ∈ slots i ∧ b ∈ slots i) ↔
        v ≤ (if k = 13 then 44 else 31 * k / 9 -
          (if k % 27 ∈ [3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25] then 1 else 0))) :=
  by sorry

/-- For k ≤ v, at most sixteen distinct k-subsets suffice for exactly the same range. -/
theorem Lemma040Comparator.design :
    ∀ (k v : Nat), 3 ≤ k → k ≤ v →
      ((∃ blocks : Finset (Finset (Fin v)), blocks.card ≤ 16 ∧
          (∀ U ∈ blocks, U.card = k) ∧
          ∀ a b : Fin v, a ≠ b → ∃ U ∈ blocks, a ∈ U ∧ b ∈ U) ↔
        v ≤ (if k = 13 then 44 else 31 * k / 9 -
          (if k % 27 ∈ [3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25] then 1 else 0))) :=
  by sorry
