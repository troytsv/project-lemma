module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Nut006.Problem006

@[expose] public section

open Classical

/-- For every odd n ≥ 3 there is a simple graph on 19n vertices whose
real adjacency kernel is a line spanned by a nowhere-zero vector.
The full automorphism group has two vertex orbits and three orbits on
unordered edges. Each labelling below is onto and identifies exactly
the elements carried to each other by some automorphism. -/
theorem Nut006Comparator.family (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    ∃ (V : Type) (fin : Fintype V), @Fintype.card V fin = 19 * n ∧
      ∃ G : SimpleGraph V,
        (Nonempty V ∧ ∃ x : V → ℝ, (∀ u, x u ≠ 0) ∧
          ∀ y : V → ℝ, (∀ u, (∑ v, if G.Adj u v then y v else 0) = 0) ↔
            ∃ c : ℝ, ∀ u, y u = c * x u) ∧
        (∃ a : V → Fin 2, Function.Surjective a ∧
          ∀ u v, a u = a v ↔ ∃ f : G ≃g G, f u = v) ∧
        (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
          ∀ d e, b d = b e ↔ ∃ f : G ≃g G, f.mapEdgeSet d = e) := by
  exact Nut19.family n hn ho
