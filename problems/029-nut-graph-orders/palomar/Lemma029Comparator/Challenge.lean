module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-- For each listed order there is a finite simple graph of that order whose real adjacency kernel is spanned by one nowhere-zero vector and whose full automorphism group has two vertex orbits and three edge orbits. -/
theorem Lemma029Comparator.literal_table_five :
  ∀ n ∈ ([2839, 4313, 5377, 6103, 9101, 9557, 11153, 11761, 12631, 16711, 23237, 24289, 25483,
    27319, 28339, 30379, 34459, 37519, 38413, 42617, 45581, 45679, 53821, 57103, 58939, 59953,
    59959, 60163, 62203, 62809, 64963, 66691, 69521, 69689, 71977, 72257, 77299, 79741, 79993,
    81377, 81493, 84001, 86683, 92263, 94901, 98029, 105181, 108733, 110333, 112183, 114181, 114223,
    114817, 116059, 119467, 120751, 127891, 129091, 129931, 133249, 137281, 137789, 139651, 140513,
    143119, 145217] : List ℕ), ∃ (X : Type) (fin : Fintype X), @Fintype.card X fin = n ∧ ∃ G :
    SimpleGraph X, (Nonempty X ∧ ∃ v : X → ℝ, (∀ a, v a ≠ 0) ∧
    ∀ f : X → ℝ, (∀ a, (∑ b ∈ @Finset.univ X fin, @ite ℝ (G.Adj a b)
      (Classical.propDecidable _) (f b) 0) = 0) ↔ ∃ t : ℝ, ∀ a, f a = t * v a) ∧
  (∃ p : X → Fin 2, Function.Surjective p ∧ ∀ x y,
      p x = p y ↔ ∃ σ : G ≃g G, σ x = y) ∧
  (∃ q : G.edgeSet → Fin 3, Function.Surjective q ∧ ∀ e d,
      q e = q d ↔ ∃ σ : G ≃g G, σ.mapEdgeSet e = d) :=
  by sorry
