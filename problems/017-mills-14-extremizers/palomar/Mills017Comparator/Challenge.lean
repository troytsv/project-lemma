module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fin.VecNotation

/-!
# Uniqueness at the first Mills number on fourteen vertices

The support records distinct incidence patterns. Vertex loads sum the weights
of the patterns containing that vertex. The Barker table records the original
fourteen patterns and their integral weights.
-/

@[expose] public section

open Finset

namespace L14

abbrev Edge := Finset (Fin 14)

def Intersecting (s : Finset Edge) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty

def load (s : Finset Edge) (w : Edge → ℝ) (i : Fin 14) : ℝ :=
  ∑ p ∈ s, if i ∈ p then w p else 0

/-- An edge and its integer weight, with vertices numbered from zero. -/
def witnessData (i : Fin 14) : Edge × ℕ :=
  (![({9, 10, 11, 12}, 5),
     ({0, 5, 7, 11}, 3),
     ({3, 4, 5, 12}, 5),
     ({6, 7, 8, 12}, 5),
     ({2, 5, 8, 9}, 5),
     ({2, 4, 6, 11}, 5),
     ({1, 5, 6, 10}, 5),
     ({2, 3, 7, 10}, 5),
     ({0, 4, 8, 10, 13}, 6),
     ({1, 4, 7, 9}, 5),
     ({1, 3, 8, 11}, 5),
     ({0, 3, 6, 9, 13}, 6),
     ({0, 1, 2, 12, 13}, 6),
     ({5, 7, 11, 13}, 3)] : Fin 14 → Edge × ℕ) i

def witness : Finset Edge := univ.image (fun i => (witnessData i).1)

def witnessWeight (p : Edge) : ℕ := ∑ i : Fin 14,
  if (witnessData i).1 = p then (witnessData i).2 else 0

end L14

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
  by sorry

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
  by sorry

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
  by sorry

/-- Every positive integral Barker replication gives equality. -/
theorem barker_replication :
  ∀ (k : ℕ), 0 < k →
    L14.Intersecting L14.witness ∧
    (∀ p ∈ L14.witness, 0 < L14.witnessWeight p * k) ∧
    (∑ p ∈ L14.witness, L14.witnessWeight p * k) = 69 * k ∧
    ∀ i : Fin 14, (∑ p ∈ L14.witness, if i ∈ p then L14.witnessWeight p * k else 0) = 21 * k :=
  by sorry

end Mills017Comparator
