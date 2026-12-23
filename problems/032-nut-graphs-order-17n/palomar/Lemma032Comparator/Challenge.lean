module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-- The required partition into seventeen cells of size n exists for some such graph exactly when n is composite, n = 3, or at least one of 3, 4, 5, 7 and 13 divides n − 1. -/
theorem Lemma032Comparator.equal_cells :
  ∀ {n : ℕ}, 3 ≤ n → Odd n → ((∃ (V : Type) (fV : Fintype V), @Fintype.card V fV = 17*n ∧
    ∃ G : SimpleGraph V, (Nonempty V ∧ ∃ z : V → ℝ, (∀ x, z x ≠ 0) ∧ ∀ v : V → ℝ,
      (∀ x, (∑ y ∈ @Finset.univ V fV, @ite ℝ (G.Adj x y)
        (Classical.propDecidable _) (v y) 0) = 0) ↔ ∃ c : ℝ, ∀ x, v x = c * z x) ∧
    (∃ a : V → Fin 2, Function.Surjective a ∧
      ∀ x y, a x = a y ↔ ∃ g : G ≃g G, g x = y) ∧
    (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
      ∀ e d, b e = b d ↔ ∃ g : G ≃g G, g.mapEdgeSet e = d) ∧
    (∃ (J : Type) (fJ : Fintype J) (label : V → J), @Fintype.card J fJ = 17 ∧
      (∀ i, Nat.card {x // label x=i} = n) ∧
      (∀ x y, label x=label y → ∃ g : G ≃g G, g x=y) ∧
      ∀ g : G ≃g G,
        (∀ x, ∃ h : G ≃g G, (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧ h x = g x) ∧
        ∀ x y, G.Adj x y → ∃ h : G ≃g G,
          (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧
          Sym2.mk (h x) (h y) = Sym2.mk (g x) (g y))) ↔
    (¬ Nat.Prime n ∨ n = 3 ∨ 4 ∣ n-1 ∨ 3 ∣ n-1 ∨ 5 ∣ n-1 ∨ 7 ∣ n-1 ∨ 13 ∣ n-1)) :=
  by sorry

/-- For prime p > 17 with p > 2(2D + 1)¹⁷, a graph of the stated kind on 17p vertices with maximum degree at most D exists exactly when some divisor of p − 1 among 3, 4, 5, 7 and 13 has respective threshold 18, 20, 20, 24 or 26 at most D. -/
theorem Lemma032Comparator.arbitrary_actions :
  ∀ {p D : ℕ}, Nat.Prime p → 17 < p → 2*(2*D+1)^17 < p →
   ((∃ (V : Type) (fV : Fintype V), @Fintype.card V fV = 17*p ∧
    ∃ G : SimpleGraph V, (Nonempty V ∧ ∃ z : V → ℝ, (∀ x, z x ≠ 0) ∧ ∀ v : V → ℝ,
      (∀ x, (∑ y ∈ @Finset.univ V fV, @ite ℝ (G.Adj x y)
        (Classical.propDecidable _) (v y) 0) = 0) ↔ ∃ c : ℝ, ∀ x, v x = c * z x) ∧
    (∃ a : V → Fin 2, Function.Surjective a ∧
      ∀ x y, a x = a y ↔ ∃ g : G ≃g G, g x = y) ∧
    (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
      ∀ e d, b e = b d ↔ ∃ g : G ≃g G, g.mapEdgeSet e = d) ∧
    (∀ x, (@Finset.filter V (G.Adj x) (fun _ => Classical.propDecidable _)
      (@Finset.univ V fV)).card ≤ D)) ↔
   ((18 ≤ D ∧ 3 ∣ p-1) ∨ (20 ≤ D ∧ (4 ∣ p-1 ∨ 5 ∣ p-1)) ∨
   (24 ≤ D ∧ 7 ∣ p-1) ∨ (26 ≤ D ∧ 13 ∣ p-1))) :=
  by sorry
