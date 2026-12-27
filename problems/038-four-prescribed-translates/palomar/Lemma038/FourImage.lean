module

public import Lemma038.FourShape
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

/-! A literal quotient-group reading of the test on representatives. -/
namespace AbelianFour
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] {a b : G}

lemma inH_subset {H : AddSubgroup G} (ha : a ∈ H) (hb : b ∈ H)
    {x : G} (h : InH a b x) : x ∈ H := by
  unfold InH Arm at h
  rcases h with rfl | (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl
  · exact H.zero_mem
  · exact ha
  · exact H.neg_mem ha
  · exact hb
  · exact H.neg_mem hb
  · exact H.add_mem ha hb
  · exact H.sub_mem ha hb
  · exact H.add_mem (H.neg_mem ha) hb
  · exact H.sub_mem (H.neg_mem ha) hb

theorem quotient_image (S : Finset G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)]
    (carrier : ∀ x, x ∈ H ↔ InH a b x) :
    QuotFree S a b ↔ Free (S.image (QuotientAddGroup.mk' H)) := by
  let f := QuotientAddGroup.mk' H
  have same (x y : G) : f x = f y ↔ InH a b (x-y) :=
    (QuotientAddGroup.eq_iff_sub_mem (N := H) (x := x) (y := y)).trans (carrier _)
  constructor
  · intro q x hx y hy z hz eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← map_add, ← map_add] at eq
    obtain ⟨i,j⟩ := q u hu v hv w hw ((same _ _).mp eq)
    exact ⟨(same _ _).mpr i,(same _ _).mpr j⟩
  · intro q x hx y hy z hz eq
    have h := (same _ _).mpr eq
    rw [map_add,map_add] at h
    obtain ⟨i,j⟩ := q (f x) (mem_image_of_mem f hx) (f y) (mem_image_of_mem f hy)
      (f z) (mem_image_of_mem f hz) h
    exact ⟨(same _ _).mp i,(same _ _).mp j⟩

end AbelianFour
