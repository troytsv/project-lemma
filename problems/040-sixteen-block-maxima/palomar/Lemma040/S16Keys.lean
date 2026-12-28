module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace Sparse16
open Finset
set_option autoImplicit false

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- The tags keep each original column distinct from every slack column. -/
def keys (F : Finset α) (I : Finset ι) : Finset (α ⊕ ι) :=
  F.image Sum.inl ∪ I.image Sum.inr

theorem mem_left (F : Finset α) (I : Finset ι) (x : α) :
    Sum.inl x ∈ keys F I ↔ x ∈ F := by
  simp [keys, mem_image]

theorem mem_right (F : Finset α) (I : Finset ι) (i : ι) :
    Sum.inr i ∈ keys F I ↔ i ∈ I := by
  simp [keys, mem_image]

private theorem key_disjoint (F : Finset α) (I : Finset ι) :
    Disjoint (F.image (Sum.inl : α → α ⊕ ι)) (I.image Sum.inr) := by
  apply Finset.disjoint_left.mpr
  intro z hz hi
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  obtain ⟨i, _, h⟩ := mem_image.mp hi
  cases h

theorem key_sum {K : Type} [AddCommMonoid K] (F : Finset α) (I : Finset ι) (f : α ⊕ ι → K) :
    (∑ y ∈ keys F I, f y) = (∑ x ∈ F, f (.inl x)) + ∑ i ∈ I, f (.inr i) := by
  have hl : Function.Injective (Sum.inl : α → α ⊕ ι) := fun _ _ => Sum.inl.inj
  have hr : Function.Injective (Sum.inr : ι → α ⊕ ι) := fun _ _ => Sum.inr.inj
  rw [keys, sum_union (key_disjoint F I), sum_image hl.injOn, sum_image hr.injOn]

theorem key_count {K : Type} [Zero K] [LinearOrder K] (F : Finset α) (I : Finset ι) (w : α ⊕ ι → K) :
    ((keys F I).filter fun z => 0 < w z).card =
      (F.filter fun x => 0 < w (.inl x)).card + (I.filter fun i => 0 < w (.inr i)).card := by
  have h : ((keys F I).filter fun z => 0 < w z) =
      keys (F.filter fun x => 0 < w (.inl x)) (I.filter fun i => 0 < w (.inr i)) := by
    ext z
    cases z with
    | inl x => simp only [mem_filter, mem_left]
    | inr i => simp only [mem_filter, mem_right]
  have hl : Function.Injective (Sum.inl : α → α ⊕ ι) := fun _ _ => Sum.inl.inj
  have hr : Function.Injective (Sum.inr : ι → α ⊕ ι) := fun _ _ => Sum.inr.inj
  rw [h, keys, card_union_of_disjoint (key_disjoint _ _),
    card_image_of_injective _ hl, card_image_of_injective _ hr]

end Sparse16
