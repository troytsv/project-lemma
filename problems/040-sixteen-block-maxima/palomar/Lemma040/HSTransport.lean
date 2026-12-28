module

public import Lemma040.HSDefs

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false

theorem transport_contacts (e : Equiv.Perm Nat) (S T : Mask) :
    contact (S.image e) (T.image e) = contact S T := by
  unfold contact
  rw [← image_inter S T e.injective, card_image_of_injective _ e.injective]

/-- Relabel the six masks and pull weights back along the inverse permutation. -/
theorem transport (e : Equiv.Perm Nat) (ok : ∀ i ∈ range 16, e i ∈ range 16)
    (F : Family) (v : Weight) (x : ℝ) (n : Nat) (h : Six F v x n) :
    Six (F.image (fun S => S.image e)) (fun T => v (T.image e.symm)) x n := by
  have inj : Function.Injective (fun S : Mask => S.image e) :=
    image_injective e.injective
  have back (S : Mask) : (S.image e).image e.symm = S := by
    rw [image_image, e.symm_comp_self, image_id]
  have total : (∑ T ∈ F.image (fun S => S.image e), v (T.image e.symm)) =
      ∑ S ∈ F, v S := by
    rw [sum_image inj.injOn]
    simp only [back]
  refine {
    six := (card_image_of_injective F inj).trans h.six
    sub := ?_
    meet := ?_
    four := ?_
    pos := h.pos
    attained := ?_
    weights := ?_
    diag := ?_
    matrix := ?_
    count := h.count
    exact_bound := ?_
    uniform := ?_
  }
  · intro A hA i hi
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact ok j (h.sub S hS hj)
  · intro A hA B hB
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hB
    rw [← image_inter S T e.injective]
    exact (h.meet S hS T hT).image e
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    exact (card_image_of_injective S e.injective).trans (h.four S hS)
  · obtain ⟨S, hS, hx⟩ := h.attained
    refine ⟨S.image e, mem_image_of_mem (fun T : Mask => T.image e) hS, ?_⟩
    simpa only [back] using hx
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    simpa only [back] using h.weights S hS
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    exact (transport_contacts e S S).trans (h.diag S hS)
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    rw [sum_image inj.injOn]
    simpa only [transport_contacts, back] using h.matrix S hS
  · rw [total]
    exact h.exact_bound
  · rw [total]
    exact h.uniform

end Heavy16
