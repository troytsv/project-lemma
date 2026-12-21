import CapCalc
import PlaneBound
import Seven

/-! The only input left after the seven-point theorem and the average. -/
namespace Edge38
open Seven Finset Reflection019
structure Threat (A : Finset ℤ) : Prop where
  n : A.card = 7
  ap : ProgressionFree A
  hit : score A = 38
  hold : ∀ z ∈ A, 31 ≤ score (A.erase z)

theorem transformed {A : Finset ℤ} (t : ℤ) {d : ℤ} (hd : d ≠ 0) :
    Threat (A.image (affine t d)) ↔ Threat A := by
  constructor
  · rintro ⟨n,ap,s,b⟩
    rw [card_image_of_injective _ (affine_injective t hd)] at n
    rw [score_image A t hd] at s
    refine ⟨n,(progressionFree_image_affine_iff _ _ hd).mp ap,s,?_⟩
    intro i hi
    rw [← score_erase A t hd i]
    exact b _ (mem_image_of_mem _ hi)
  · rintro ⟨n,ap,s,b⟩
    refine ⟨(card_image_of_injective _ (affine_injective t hd)).trans n,
      (progressionFree_image_affine_iff _ _ hd).mpr ap,(score_image _ t hd).trans s,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [score_erase A t hd i]
    exact b i hi

theorem Threat.scale {A : Finset ℤ} (h : Threat A) (t : ℤ) {d : ℤ} (hd : d ≠ 0) :
    Threat (A.image (affine t d)) := (transformed t hd).mpr h
theorem Threat.pull {A : Finset ℤ} {t d : ℤ} (h : Threat (A.image (affine t d))) (hd : d ≠ 0) :
    Threat A := (transformed t hd).mp h
end Edge38
