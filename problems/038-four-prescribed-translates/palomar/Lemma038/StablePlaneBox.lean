module

public import Lemma038.FourForward

@[expose] public section

/-! Finite invariant boxes for two short cycles, including dependent axes. -/
namespace AbelianFour.Stability
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def offsets (a : G) : Finset G := {0, a, a+a, a+a+a}

private lemma offsets_card (a : G) : (offsets a).card ≤ 4 := by
  unfold offsets
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_singleton _).le

private lemma offsets_step {a u : G} (ha : a+a+a = 0 ∨ a+a+a+a = 0)
    (hu : u ∈ offsets a) : u+a ∈ offsets a := by
  simp only [offsets, mem_insert, mem_singleton] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (zero_add _))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases ha with h | h
    · exact Or.inr (Or.inl (by rw [h, zero_add]))
    · exact Or.inl h

omit [DecidableEq G] in
private lemma cycle_iff {a : G} {H : Finset G} (ha : a+a+a = 0 ∨ a+a+a+a = 0)
    (step : ∀ y ∈ H, y+a ∈ H) : ∀ y, y+a ∈ H ↔ y ∈ H := by
  intro y
  refine ⟨?_, step y⟩
  intro h
  have h3 := step _ (step _ h)
  rcases ha with e | e
  · rw [show y+a+a+a = y+(a+a+a) by abel, e, add_zero] at h3
    exact h3
  · have h4 := step _ h3
    rw [show y+a+a+a+a = y+(a+a+a+a) by abel, e, add_zero] at h4
    exact h4

theorem box (x a b : G) (sa : a+a+a = 0 ∨ a+a+a+a = 0)
    (sb : b+b+b = 0 ∨ b+b+b+b = 0) :
    ∃ H : Finset G, x ∈ H ∧ H.card ≤ 16 ∧
      (∀ y, y+a ∈ H ↔ y ∈ H) ∧ (∀ y, y+b ∈ H ↔ y ∈ H) := by
  let H := (offsets a ×ˢ offsets b).image (fun p => x+p.1+p.2)
  refine ⟨H, ?_, ?_, cycle_iff sa ?_, cycle_iff sb ?_⟩
  · exact mem_image.mpr ⟨(0,0), mem_product.mpr
      ⟨by simp [offsets], by simp [offsets]⟩, by simp⟩
  · refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (offsets_card a) (offsets_card b)
  · intro y hy
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    refine mem_image.mpr ⟨(u+a,v), mem_product.mpr ⟨offsets_step sa hu,hv⟩, ?_⟩
    change x+(u+a)+v = x+u+v+a
    abel
  · intro y hy
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    refine mem_image.mpr ⟨(u,v+b), mem_product.mpr ⟨hu,offsets_step sb hv⟩, ?_⟩
    change x+u+(v+b) = x+u+v+b
    exact (add_assoc _ _ _).symm

end AbelianFour.Stability
