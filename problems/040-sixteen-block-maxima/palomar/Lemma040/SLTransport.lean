module

public import Lemma040.SLData

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false

variable {k v : Nat} {A : Family} {w : Mask → Nat}

private theorem mask_injective (e : Equiv.Perm Nat) :
    Function.Injective (fun S : Mask => S.image e) :=
  image_injective e.injective

theorem pull_apply (e : Equiv.Perm Nat) (w : Mask → Nat) (S : Mask) :
    pull e w (S.image e) = w S := by
  rw [pull, image_image, e.symm_comp_self, image_id]

theorem load_send (e : Equiv.Perm Nat) (A : Family) (w : Mask → Nat) (i : Nat) :
    Weighted.load (send e A) (pull e w) (e i) = Weighted.load A w i := by
  have hit (S : Mask) : e i ∈ S.image e ↔ i ∈ S := by
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := mem_image.mp hi
      exact e.injective he ▸ hj
    · exact fun hi => mem_image_of_mem e hi
  change Weighted.load (A.image (fun S => S.image e)) (pull e w) (e i) = _
  unfold Weighted.load
  rw [filter_image, sum_image (mask_injective e).injOn]
  simp only [hit, pull_apply]

theorem reweight (e : Equiv.Perm Nat) (fix : fixes e) (h : Weighted k v A w) :
    Weighted k v (send e A) (pull e w) := by
  have full : (range 16).image e = range 16 := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      apply mem_range.mpr
      by_contra ge
      have eq := e.injective (fix (e j) (Nat.le_of_not_lt ge))
      rw [eq] at ge
      exact ge (mem_range.mp hj)
    · exact (card_image_of_injective _ e.injective).ge
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    rw [← full]
    exact image_subset_image (h.sub S hs)
  · intro T ht U hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hu
    rw [← image_inter _ _ e.injective]
    exact (h.meet S hs R hr).image e
  · intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    rw [pull_apply]
    exact h.pos S hs
  · change (∑ T ∈ A.image (fun S => S.image e), pull e w T) = v
    rw [sum_image (mask_injective e).injOn]
    simpa only [pull_apply] using h.total
  · intro i hi
    rw [← full] at hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have bound := h.load_le j hj
    rw [← load_send e A w j, Weighted.load, sum_filter] at bound
    exact bound

theorem permute_fours (e : Equiv.Perm Nat) (A : Family) :
    Weighted.fours (send e A) = send e (Weighted.fours A) := by
  change Weighted.fours (A.image (fun S => S.image e)) = (Weighted.fours A).image (fun S => S.image e)
  unfold Weighted.fours
  rw [filter_image]
  simp only [card_image_of_injective _ e.injective]

theorem permute_size (e : Equiv.Perm Nat) (sz : ∀ S ∈ A, 4 ≤ S.card) :
    ∀ S ∈ send e A, 4 ≤ S.card := by
  intro T ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  rw [card_image_of_injective _ e.injective]
  exact sz S hs

end Capacity16.Pencil7
