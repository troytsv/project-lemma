module

public import Lemma039.Spare

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

/-- Unmarked occurrences of the same label are pairwise in different columns.
    A mark can be redundant. -/
def Covers (P : Layout k n) (B : Finset (Fin k × Fin n)) : Prop :=
  ∀ i j x, i ≠ j → P i x = P j x → (i,x) ∈ B ∨ (j,x) ∈ B

theorem exchange_away {P : Layout k n} {i : Fin k} {x y : Fin n}
    (hx : ∀ j, P i y ≠ P j x) (hy : ∀ j, P i x ≠ P j y)
    {j : Fin k} (hji : j ≠ i) {u : Fin n}
    (h : exchange P i x y i u = exchange P i x y j u) :
    u ≠ x ∧ P i u = P j u := by
  rw [exchange, Function.update_self, Function.update_of_ne hji, Equiv.trans_apply] at h
  by_cases hux : u = x
  · rw [hux,Equiv.swap_apply_left] at h
    exact False.elim (hx j h)
  by_cases huy : u = y
  · rw [huy,Equiv.swap_apply_right] at h
    exact False.elim (hy j h)
  rw [Equiv.swap_apply_of_ne_of_ne hux huy] at h
  exact ⟨hux,h⟩

theorem drop_mark {P : Layout k n} {i : Fin k} {x y : Fin n}
    {B : Finset (Fin k × Fin n)} (h : Covers P (insert (i,x) B))
    (hx : ∀ j, P i y ≠ P j x) (hy : ∀ j, P i x ≠ P j y) :
    Covers (exchange P i x y) B := by
  intro r s u hrs he
  by_cases hr : r = i
  · subst r
    obtain ⟨hu,hcol⟩ := exchange_away hx hy hrs.symm he
    simpa [hu,hrs.symm] using h _ _ _ hrs hcol
  by_cases hs : s = i
  · subst s
    obtain ⟨hu,hcol⟩ := exchange_away hx hy hrs he.symm
    simpa [hu,hr] using h _ _ _ hrs hcol.symm
  rw [exchange,Function.update_of_ne hr,Function.update_of_ne hs] at he
  simpa [hr,hs] using h _ _ _ hrs he

theorem repair (hkn : 4*k+2 ≤ n) (B : Finset (Fin k × Fin n)) (P : Layout k n)
    (h : Covers P B) :
    ∃ R : LatinRectangle.Rectangle k n,
      LatinRectangle.imbalance R ≤ raw P + 4*k*n*(#B:ℚ) := by
  induction B using Finset.induction_on generalizing P with
  | empty =>
    have hu (x : Fin n) : Function.Injective (fun i => P i x) := by
      intro i j he
      by_contra hn
      have := h _ _ x hn he
      simp at this
    refine ⟨⟨P,hu⟩,?_⟩
    change raw P ≤ _
    simp
  | @insert z B hz ih =>
    obtain ⟨i,x⟩ := z
    obtain ⟨y,hcost,hx,hy⟩ := spare P hkn i x
    obtain ⟨R,hR⟩ := ih _ (drop_mark h hx hy)
    have hstep := mul_le_mul_of_nonneg_left (exchange_step _ _ _ _ hcost)
      (Nat.cast_nonneg (α:=ℚ) n)
    refine ⟨R,?_⟩
    rw [card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one]
    linarith only [hR, hstep, travel_cost P (exchange P i x y)]

end LatinGrid
