import BasisSpan014
import Mathlib.Tactic

namespace OneOverlap020.Control

open DihedralGroup

/-- Both orientations of the `2,5` one-overlap split at three. -/
def basisThree (rotationShort : Bool) : Finset (DihedralGroup 9) :=
  if rotationShort then
    {r 0, r 8, sr 0, sr 2, sr 4, sr 6, sr 8}
  else
    {r 0, r 7, r 5, r 3, r 1, sr 0, sr 1}

private def rotationRows (S : Finset (DihedralGroup 9)) : Finset (ZMod 9) :=
  Finset.univ.filter fun i ↦ r (-i) ∈ S

private def reflectionRows (S : Finset (DihedralGroup 9)) : Finset (ZMod 9) :=
  Finset.univ.filter fun i ↦ sr i ∈ S

private theorem rotations_eq (S : Finset (DihedralGroup 9)) :
    BasisSpan014.rotations S = rotationRows S := by
  ext i
  simp [rotationRows]

private theorem reflections_eq (S : Finset (DihedralGroup 9)) :
    BasisSpan014.reflections S = reflectionRows S := by
  ext i
  simp [reflectionRows]

theorem basisThree_rotate_card (rotationShort : Bool) :
    (BasisSpan014.rotations (basisThree rotationShort)).card = if rotationShort then 2 else 5 := by
  rw [rotations_eq]
  cases rotationShort <;> decide +kernel

theorem basisThree_reflect_card (rotationShort : Bool) :
    (BasisSpan014.reflections (basisThree rotationShort)).card = if rotationShort then 5 else 2 := by
  rw [reflections_eq]
  cases rotationShort <;> decide +kernel

theorem basisThree_card (rotationShort : Bool) : (basisThree rotationShort).card = 7 := by
  cases rotationShort <;> decide +kernel

theorem basisThree_quotients (rotationShort : Bool) :
    ((basisThree rotationShort) ×ˢ (basisThree rotationShort)).image (fun z ↦ z.1 * z.2⁻¹) =
      Finset.univ := by
  cases rotationShort <;> decide +kernel

/-- At p=3, both orientations of the one-overlap split occur in a physical
difference basis of size seven. The group has nine rotations and order eighteen. -/
theorem exists_sharp_one_overlap_three (rotationShort : Bool) :
    ∃ S : Finset (DihedralGroup 9), S.card = 7 ∧
      (BasisSpan014.rotations S).card = (if rotationShort then 2 else 5) ∧
      (BasisSpan014.reflections S).card = (if rotationShort then 5 else 2) ∧
      ∀ g, ∃ x ∈ S, ∃ y ∈ S, x * y⁻¹ = g := by
  refine ⟨basisThree rotationShort, basisThree_card rotationShort,
    basisThree_rotate_card rotationShort, basisThree_reflect_card rotationShort, ?_⟩
  intro g
  have hm : g ∈ ((basisThree rotationShort) ×ˢ (basisThree rotationShort)).image
      (fun z ↦ z.1 * z.2⁻¹) := by
    rw [basisThree_quotients]
    exact Finset.mem_univ _
  obtain ⟨⟨x,y⟩, hxy, h⟩ := Finset.mem_image.mp hm
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  exact ⟨x,hx,y,hy,h⟩

#print axioms basisThree_quotients
#print axioms exists_sharp_one_overlap_three

end OneOverlap020.Control
