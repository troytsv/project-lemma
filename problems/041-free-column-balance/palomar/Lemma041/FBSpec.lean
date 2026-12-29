module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
A free binary column is specified by the set of rows where it is one.
C j is any class of rows on which both symbols must occur, for example
the rows giving a prescribed level to a nonfree parameter.
-/

namespace FreeBalance
open Finset
variable {α ι γ : Type*} [DecidableEq α]

def Side (s X Y : Finset α) : Prop := Y = X ∨ Y = s \ X

def Meet (X Y : Finset α) : Prop := ∃ a ∈ X, a ∈ Y

structure Covered (s : Finset α) (A : ι → Finset α) (C : γ → Finset α) : Prop where
  inside : ∀ i, A i ⊆ s
  rows : ∀ j, C j ⊆ s
  pair : ∀ i k, i ≠ k → ∀ X, Side s (A i) X → ∀ Y, Side s (A k) Y → Meet X Y
  cross : ∀ i j, ∀ X, Side s (A i) X → Meet X (C j)

/-- Old rows are on the left and extra copies of rows from d on the right. -/
def repeatRows (d : Finset α) (C : γ → Finset α) (j : γ) : Finset (α ⊕ α) :=
  (C j).disjSum (C j ∩ d)

/-- All supports have half-size rounded down, with a common first one. -/
def Canonical (s : Finset α) (A : ι → Finset α) : Prop :=
  ∃ p ∈ s, ∀ i, p ∈ A i ∧ (A i).card = s.card / 2

theorem Side.inside {s X Y : Finset α} (h : Side s X Y) (hx : X ⊆ s) : Y ⊆ s := by
  rcases h with rfl|rfl
  · exact hx
  · exact sdiff_subset

theorem Side.other {s X Y : Finset α} (h : Side s X Y) (hx : X ⊆ s) :
    Side s X (s \ Y) := by
  rcases h with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl (Finset.sdiff_sdiff_eq_self hx)

theorem Covered.anti {s : Finset α} {A B : ι → Finset α} {C : γ → Finset α}
    (h : Covered s A C) (side : ∀ i, Side s (A i) (B i))
    (i j : ι) (sub : B i ⊆ B j) : i = j := by
  by_contra ne
  obtain ⟨a, ha, ha'⟩ := h.pair i j ne _ (side i) _ ((side j).other (h.inside j))
  exact (mem_sdiff.mp ha').2 (sub ha)

theorem Covered.two {s : Finset α} {A B : ι → Finset α} {C : γ → Finset α}
    (h : Covered s A C) (side : ∀ i, Side s (A i) (B i))
    {i j : ι} (ne : i ≠ j) : 2 ≤ (B i).card := by
  obtain ⟨a, ha, ha'⟩ := h.pair i j ne _ (side i) _ (side j)
  obtain ⟨b, hb, hb'⟩ := h.pair i j ne _ (side i) _ ((side j).other (h.inside j))
  by_contra! lt
  exact (mem_sdiff.mp hb').2 ((card_le_one.mp (by omega : (B i).card ≤ 1) a ha b hb) ▸ ha')

end FreeBalance
