module

public import Mills017

/-!
# Uniqueness at the first Mills number on fourteen vertices

The support records distinct incidence patterns. Vertex loads sum the weights
of the patterns containing that vertex. The Barker table records the original
fourteen patterns and their integral weights.
-/

@[expose] public section

open Finset

namespace Mills017Comparator

/-- The positive real extremizer at unit capacity is a single Barker copy. -/
theorem barker_unique :
  ∀ (s : Finset (Finset (Fin 14))) (w : Finset (Fin 14) → ℝ),
    L14.Intersecting s →
    (∀ p ∈ s, 0 < w p) →
    (∀ i : Fin 14, L14.load s w i ≤ 1) →
    (∑ p ∈ s, w p) = (23 : ℝ) / 7 →
    ∃ e : Equiv.Perm (Fin 14),
      s = L14.witness.map e.finsetCongr.toEmbedding ∧
        ∀ p ∈ L14.witness, 21 * w (e.finsetCongr p) = (L14.witnessWeight p : ℝ) :=
  Mills017.barker_unique

/-- The same classification at total probability one. -/
theorem barker_probability_unique :
  ∀ (s : Finset (Finset (Fin 14))) (w : Finset (Fin 14) → ℝ),
    L14.Intersecting s →
    (∀ p ∈ s, 0 < w p) →
    (∀ i : Fin 14, L14.load s w i ≤ (7 : ℝ) / 23) →
    (∑ p ∈ s, w p) = 1 →
    ∃ e : Equiv.Perm (Fin 14),
      s = L14.witness.map e.finsetCongr.toEmbedding ∧
        ∀ p ∈ L14.witness, 69 * w (e.finsetCongr p) = (L14.witnessWeight p : ℝ) :=
  Mills017.barker_probability_unique

/-- Every optimal positive multiplicity cover is a positive integral Barker replication. -/
theorem barker_multiplicity_unique :
  ∀ (s : Finset (Finset (Fin 14))) (n : Finset (Fin 14) → ℕ),
    L14.Intersecting s →
    (∀ p ∈ s, 0 < n p) →
    0 < (∑ p ∈ s, n p) →
    (∀ i : Fin 14, 23 * (∑ p ∈ s, if i ∈ p then n p else 0) ≤ 7 * (∑ p ∈ s, n p)) →
    ∃ (e : Equiv.Perm (Fin 14)) (k : ℕ), 0 < k ∧ (∑ p ∈ s, n p) = 69 * k ∧
      s = L14.witness.map e.finsetCongr.toEmbedding ∧
        ∀ p ∈ L14.witness, n (e.finsetCongr p) = L14.witnessWeight p * k :=
  Mills017.barker_multiplicity_unique

/-- Every positive integral Barker replication gives equality. -/
theorem barker_replication :
  ∀ (k : ℕ), 0 < k →
    L14.Intersecting L14.witness ∧
    (∀ p ∈ L14.witness, 0 < L14.witnessWeight p * k) ∧
    (∑ p ∈ L14.witness, L14.witnessWeight p * k) = 69 * k ∧
    ∀ i : Fin 14, (∑ p ∈ L14.witness, if i ∈ p then L14.witnessWeight p * k else 0) = 21 * k :=
  Mills017.barker_replication

end Mills017Comparator
