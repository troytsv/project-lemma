module

public import Mathlib.Data.Finset.Powerset
public import Design013.NoSix

@[expose] public section

/-- In a simple 3-(16,7,5) design, distinct blocks meet in at most
five points. They remain distinct after deletion of any subset of at
most three points. No group action is assumed. -/
theorem Design013Comparator.intersection_and_deletion
    (F : Finset (Finset (Fin 16)))
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ T : Finset (Fin 16), T.card = 3 → (F.filter (T ⊆ ·)).card = 5) :
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 5) ∧
    (∀ D : Finset (Fin 16), D.card ≤ 3 →
      ∀ A ∈ F, ∀ B ∈ F, A \ D = B \ D → A = B) := by
  constructor
  · intro A ha B hb
    exact Design16.FourthOrder.block_intersection_le_five F A B sz bal ha hb
  · intro D hd A ha B hb
    exact Design16.FourthOrder.deleting_three_points_injective F D A B sz bal hd ha hb
