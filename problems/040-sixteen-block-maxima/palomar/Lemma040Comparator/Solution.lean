module

public import Lemma040.C16Sharp

@[expose] public section

/-- Pair coverings by indexed blocks of bounded size. -/
theorem Lemma040Comparator.threshold :
    ∀ (k v : Nat), 3 ≤ k → ((∃ slots : Fin 16 → Finset (Fin v), (∀ i : Fin 16, (slots i).card ≤ k)
    ∧ ∀ a b : Fin v, a ≠ b → ∃ i : Fin 16, a ∈ slots i ∧ b ∈ slots i) ↔ v ≤ (if k = 13 then 44
    else 31 * k / 9 - (if k % 27 ∈ [3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25] then 1 else 0))) :=
  @Capacity16.threshold

/-- Pair coverings by at most sixteen distinct full blocks. -/
theorem Lemma040Comparator.design :
    ∀ (k v : Nat), 3 ≤ k → k ≤ v → ((∃ blocks : Finset (Finset (Fin v)), blocks.card ≤ 16 ∧ (∀ U ∈
    blocks, U.card = k) ∧ ∀ a b : Fin v, a ≠ b → ∃ U ∈ blocks, a ∈ U ∧ b ∈ U) ↔ v ≤ (if k = 13
    then 44 else 31 * k / 9 - (if k % 27 ∈ [3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25] then 1
    else 0))) :=
  @Capacity16.design
