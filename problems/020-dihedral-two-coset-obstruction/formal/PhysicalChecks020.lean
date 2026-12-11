import PhysicalSpecification020
import SmallPhysical020

namespace OneOverlap020.PhysicalSpecification

open DihedralGroup Finset

theorem excludes_5_10_at_seven (S : Finset (DihedralGroup (7*7)))
    (h : DifferenceBasis S) : ¬ HasSplit S 5 10 :=
  fun split => physical7 S h ((legacy_hasSplit S 5 10).1 split)

theorem excludes_10_17_at_thirteen (S : Finset (DihedralGroup (13*13)))
    (h : DifferenceBasis S) : ¬ HasSplit S 10 17 :=
  fun split => physical13 S h ((legacy_hasSplit S 10 17).1 split)

theorem excludes_sharp_one_surplus_at_seven (S : Finset (DihedralGroup (7*7)))
    (h : DifferenceBasis S) :
    ¬ (S.card = 15 ∧ (rotationExponents S).card * (reflectionExponents S).card = 50) :=
  excludes_sharp_one_surplus_of_excludes_split (s := 2) (by decide) S (excludes_5_10_at_seven S h)

theorem excludes_sharp_one_surplus_at_thirteen (S : Finset (DihedralGroup (13*13)))
    (h : DifferenceBasis S) :
    ¬ (S.card = 27 ∧ (rotationExponents S).card * (reflectionExponents S).card = 170) :=
  excludes_sharp_one_surplus_of_excludes_split (s := 3) (by decide) S (excludes_10_17_at_thirteen S h)

/-- Independently checked centered controls in the physical `r i`, `sr i` convention. -/
def sharpWitnessThree (rotationShort : Bool) : Finset (DihedralGroup 9) :=
  if rotationShort then {r 1, r 8, sr 0, sr 1, sr 4, sr 5, sr 8}
  else {r 0, r 1, r 4, r 5, r 8, sr 1, sr 8}

theorem sharpWitnessThree_card_and_quotients (rotationShort : Bool) :
    (sharpWitnessThree rotationShort).card = 7 ∧
      ((sharpWitnessThree rotationShort) ×ˢ (sharpWitnessThree rotationShort)).image
        (fun z => z.1 * z.2⁻¹) = univ := by
  cases rotationShort <;> decide +kernel

theorem sharpWitnessThree_raw_split (rotationShort : Bool) :
    (rotationExponents (sharpWitnessThree rotationShort)).card = (if rotationShort then 2 else 5) ∧
    (reflectionExponents (sharpWitnessThree rotationShort)).card = (if rotationShort then 5 else 2) := by
  let rotationRows (S : Finset (DihedralGroup 9)) := univ.filter fun i => r i ∈ S
  let reflectionRows (S : Finset (DihedralGroup 9)) := univ.filter fun i => sr i ∈ S
  have hrot : rotationExponents (sharpWitnessThree rotationShort) =
      rotationRows (sharpWitnessThree rotationShort) := by
    ext i
    simp [rotationRows]
  have hrefl : reflectionExponents (sharpWitnessThree rotationShort) =
      reflectionRows (sharpWitnessThree rotationShort) := by
    ext i
    simp [reflectionRows]
  rw [hrot, hrefl]
  cases rotationShort <;> decide +kernel

theorem exists_sharp_one_surplus_at_three (rotationShort : Bool) :
    ∃ S : Finset (DihedralGroup 9), DifferenceBasis S ∧ S.card = 7 ∧
      (rotationExponents S).card = (if rotationShort then 2 else 5) ∧
      (reflectionExponents S).card = (if rotationShort then 5 else 2) := by
  obtain ⟨hsize, hcoverage⟩ := sharpWitnessThree_card_and_quotients rotationShort
  refine ⟨sharpWitnessThree rotationShort, ?_, hsize, sharpWitnessThree_raw_split rotationShort⟩
  intro g
  have hg : g ∈ ((sharpWitnessThree rotationShort) ×ˢ (sharpWitnessThree rotationShort)).image
      (fun z => z.1 * z.2⁻¹) := hcoverage ▸ mem_univ g
  obtain ⟨⟨x, y⟩, hxy, hq⟩ := mem_image.mp hg
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  exact ⟨x, hx, y, hy, hq⟩

#print axioms excludes_sharp_one_surplus_at_seven
#print axioms excludes_sharp_one_surplus_at_thirteen
#print axioms exists_sharp_one_surplus_at_three

end OneOverlap020.PhysicalSpecification
