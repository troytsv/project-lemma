import AbelianParts
import AbelianPacking

/-!
# Instances for the stock statement checker

The mathematical theorems are universe-polymorphic. These are their
Type 0 instances, so the release checker can build its expected constants
with no level arguments. The local replay also checks the general types.
-/

namespace AbelianTriple.Checked

theorem sum_bound (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ap : Free S) (f : Free T) (n : T.card = 3) :
    2 * S.card ≤ (sums S T).card :=
  AbelianTriple.sum_bound S T ap f n

theorem connected_excess (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ap : Free S) (f : Free T) (n : T.card = 3) (c : Connected S T) :
    ((sums S T).card = 2*S.card ∨ (sums S T).card = 2*S.card + 1) ∧
    ((sums S T).card = 2*S.card + 1 ↔ Peels S T) :=
  AbelianTriple.connected_excess S T ap f n c

theorem tree_count (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ap : Free S) (f : Free T) (n : T.card = 3) :
    ∃ F : Finset (Finset G),
      (∀ C : Finset G, C ∈ F ↔ C ⊆ S ∧ Connected C T ∧ Separate S T C ∧ Peels C T) ∧
      (sums S T).card = 2*S.card + F.card :=
  AbelianTriple.tree_count S T ap f n

theorem two_representatives (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ap : Free S) (f : Free T) (n : T.card = 3) :
    ∃ g : {x // x ∈ S} × Fin 2 → G, Function.Injective g ∧
      ∀ z, ∃ t ∈ T, g z = z.1.val + t :=
  AbelianTriple.two_representatives S T ap f n

end AbelianTriple.Checked
