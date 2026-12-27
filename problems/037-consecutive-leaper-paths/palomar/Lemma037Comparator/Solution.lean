module

public import Proof.CompareAll

@[expose] public section

/-- Project Lemma 037, Theorems 1 and 2. On every stated board the two lengths
are attained and optimal. With at least three extra columns the middle jump
criterion gives exactly the ordered jumps and their possible departure visits. -/
theorem Lemma037Comparator.table :
  ∀ r n : ℕ, 3 ≤ r → 3*r+1 ≤ n →
   (∃ v : Fin (Expected.pathAnswer r n) → Absolute.Cell r n, Absolute.Path v) ∧
   (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Path v → m ≤ Expected.pathAnswer r n) ∧
   (∃ v : Fin (Expected.cycleAnswer r n) → Absolute.Cell r n, Absolute.Cycle v) ∧
   (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Cycle v → m ≤ Expected.cycleAnswer r n) ∧
   (3*r+4 ≤ n → Absolute.MiddlePositions r n) :=
  @Compare.all
