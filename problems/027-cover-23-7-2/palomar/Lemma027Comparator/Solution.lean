module

public import Lemma027.Answer

@[expose] public section

/-- A pair covering on 23 points with m blocks of size at most seven exists exactly when m ≥ 16. -/
theorem Lemma027Comparator.minimum_on_twenty_three :
  ∀ m : ℕ, (∃ F : Fin m → Finset (Fin 23), (∀ i, (F i).card ≤ 7) ∧
    ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i) ↔ 16 ≤ m :=
  @SmallSeven.atTwentyThree

/-- For each m from 13 through 15, a pair covering on n points with m blocks of size at most seven exists exactly when n ≤ 22. -/
theorem Lemma027Comparator.three_equal_maxima :
  ∀ m n : ℕ, 13 ≤ m → m ≤ 15 →
    ((∃ F : Fin m → Finset (Fin n), (∀ i, (F i).card ≤ 7) ∧
      ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i) ↔ n ≤ 22) :=
  @SmallSeven.plateau

/-- One block of size eight and fourteen blocks of size seven can cover all pairs on 23 points. -/
theorem Lemma027Comparator.one_extra_place :
  ∃ F : Fin 15 → Finset (Fin 23), (F 0).card = 8 ∧ (∀ i, i ≠ 0 → (F i).card = 7) ∧
    ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i :=
  @SmallSeven.oneExtra
