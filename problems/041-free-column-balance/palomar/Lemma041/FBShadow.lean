module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
Count the immediate extensions of a uniform family once at each endpoint.
-/
namespace FreeBalance
open Finset

variable {α ι : Type*}

/-- A version for an indexed family, with an arbitrary containing layer. -/
theorem growth (Y : Finset α) (S : Finset ι) (x : ι → Finset α)
    (U : Finset (Finset α)) (t : ℕ)
    (hs : ∀ i ∈ S, x i ⊆ Y ∧ (x i).card = t)
    (hi : Set.InjOn x (S : Set ι))
    (hu : ∀ y ∈ U, y.card = t + 1)
    (he : ∀ i ∈ S, ∀ y : Finset α, y ⊆ Y → y.card = t + 1 → x i ⊆ y → y ∈ U) :
    S.card * (Y.card - t) ≤ U.card * (t + 1) := by
  classical
  have forward (i) (h : i ∈ S) : Y.card - t ≤
      (U.filter (fun y => x i ⊆ y)).card := by
    obtain ⟨sub, size⟩ := hs i h
    rw [← size, ← card_sdiff_of_subset sub]
    apply card_le_card_of_injOn (fun p => insert p (x i))
    · intro p hp
      obtain ⟨hy, hx⟩ := mem_sdiff.mp hp
      refine mem_filter.mpr ⟨he i h _ (insert_subset hy sub) ?_ (subset_insert _ _),
        subset_insert _ _⟩
      rw [card_insert_of_notMem hx, size]
    · intro a ha b _ hab
      change insert a (x i) = insert b (x i) at hab
      exact (mem_insert.mp (hab ▸ mem_insert_self a (x i) : a ∈ insert b (x i))).resolve_right
        (mem_sdiff.mp ha).2
  have backward (y) (h : y ∈ U) :
      (S.filter (fun i => x i ⊆ y)).card ≤ t + 1 := by
    let D := S.filter (fun i => x i ⊆ y)
    have hsub : D.image x ⊆ y.image (fun p => y.erase p) := by
      intro s hs'
      obtain ⟨i, hd, rfl⟩ := mem_image.mp hs'
      obtain ⟨his, sub⟩ := mem_filter.mp hd
      obtain ⟨a, ha, e⟩ := exists_eq_insert_iff.mpr
        ⟨sub, by rw [(hs i his).2, hu y h]⟩
      refine mem_image.mpr ⟨a, e ▸ mem_insert_self a (x i), ?_⟩
      rw [← e, erase_insert ha]
    have hi' : Set.InjOn x (D : Set ι) := hi.mono (by
      intro i hd
      exact (mem_filter.mp hd).1)
    change D.card ≤ _
    rw [← card_image_of_injOn hi']
    exact (card_le_card hsub).trans (card_image_le.trans_eq (hu y h))
  calc
    _ = ∑ _i ∈ S, (Y.card - t) := by simp
    _ ≤ ∑ i ∈ S, (U.filter (fun y => x i ⊆ y)).card := sum_le_sum forward
    _ = ∑ y ∈ U, (S.filter (fun i => x i ⊆ y)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ U, (t + 1) := sum_le_sum backward
    _ = _ := by simp

end FreeBalance
