module

public import Lemma040.GLView
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

/- The only finite search is over the 84 three-cell subsets of the grid. -/
private theorem transversal_line :
    ∀ A ∈ powersetCard 3 cells, (∀ R ∈ rows, (A ∩ R).card = 1) →
      (∀ C ∈ cols, (A ∩ C).card = 1) → A ∈ lines := by
  decide +kernel

private theorem doubled_strip :
    ∀ i ∈ hubs, ∀ A ∈ powersetCard 3 cells,
      (∀ C ∈ side (opp i), (A ∩ C).card = 1) → A ∉ side i → A ∉ lines →
      ∃ R ∈ side i, ∃ z ∈ R, (A ∩ R).card = 2 ∧ z ∉ A ∧
        (∀ L ∈ lines, z ∈ L → Disjoint A L) ∧
        (∀ a ∈ A, a ∉ R → ∀ b ∈ A, b ∉ R → a = b) ∧
        (∀ a ∈ A, a ∉ R → ∀ C ∈ side (opp i), a ∈ C → z ∈ C) := by
  decide +kernel

private theorem no_hub_line {T : Family} {w : Mask → Nat} {m h : Nat}
    (d : View T w m h) {X : Mask} (x : X ∈ T) (a : 0 ∉ X) (b : 7 ∉ X) :
    cell X ∈ lines :=
  transversal_line (cell X) (mem_powersetCard.mpr ⟨inter_subset_right, (d.tri X x).2.1⟩)
    (d.transversal X x 0 (by decide) a) (d.transversal X x 7 (by decide) b)

/-- A nondiagonal triple has one hub. The unused cell on its doubled strip
    lies on two missed diagonals and across from the single outside cell. -/
theorem off_shape {T : Family} {w : Mask → Nat} {m h : Nat}
    (d : View T w m h) {X : Mask} (x : X ∈ T) (off : cell X ∉ lines) :
    ∃ i ∈ hubs, i ∈ X ∧ ∃ R ∈ side i, ∃ z ∈ R, (cell X ∩ R).card = 2 ∧ z ∉ cell X ∧
      (∀ L ∈ lines, z ∈ L → Disjoint (cell X) L) ∧
      (∀ a ∈ cell X, a ∉ R → ∀ b ∈ cell X, b ∉ R → a = b) ∧
      (∀ a ∈ cell X, a ∉ R → ∀ C ∈ side (opp i), a ∈ C → z ∈ C) := by
  have hub : ∃ i ∈ hubs, i ∈ X := by
    by_cases a : 0 ∈ X
    · exact ⟨0, by decide, a⟩
    by_cases b : 7 ∈ X
    · exact ⟨7, by decide, b⟩
    exact (off (no_hub_line d x a b)).elim
  obtain ⟨i, hi, ix⟩ := hub
  obtain ⟨ho, ci, co, ne⟩ :=
    (show ∀ j ∈ hubs, opp j ∈ hubs ∧ j ∈ center ∧ opp j ∈ center ∧ j ≠ opp j
      by decide) i hi
  have absent : opp i ∉ X := by
    intro oi
    have p : i ∈ core X := mem_inter.mpr ⟨ix, ci⟩
    have q : opp i ∈ core X := mem_inter.mpr ⟨oi, co⟩
    obtain ⟨j, hj⟩ := card_eq_one.mp (d.tri X x).1
    rw [hj] at p q
    exact ne ((mem_singleton.mp p).trans (mem_singleton.mp q).symm)
  exact ⟨i, hi, ix, doubled_strip i hi (cell X)
    (mem_powersetCard.mpr ⟨inter_subset_right, (d.tri X x).2.1⟩)
    (d.transversal X x (opp i) ho absent) (d.proper X x i hi ix) off⟩

end Capacity16.Grid
