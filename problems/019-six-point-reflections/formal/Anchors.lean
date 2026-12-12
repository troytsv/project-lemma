import Physical
import PhysicalDeletion

namespace Anchors

open Finset Prime019

private theorem collision {p : ℕ} {B : Finset (ZMod p)} (hc : B.card = 5)
    (hf : Prime019.ProgressionFree B) (hs : (Prime019.reflections B).card ≤ 21) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ 2*a-b = 2*c-d := by
  have hsplit : (Prime019.reflections B).card = B.card + (Modular019.offReflections B).card :=
    Modular019.card_reflections_eq_card_add_offReflections hf
  let f : ZMod p × ZMod p → ZMod p := fun q => 2*q.1-q.2
  have hlt : (B.offDiag.image f).card < B.offDiag.card := by
    rw [offDiag_card, hc]
    change (Modular019.offReflections B).card < 5*5-5
    omega
  obtain ⟨⟨a,b⟩,hab,⟨c,d⟩,hcd,hne,he⟩ :=
    exists_ne_map_eq_of_card_image_lt hlt
  obtain ⟨ha,hb,hab'⟩ := mem_offDiag.mp hab
  obtain ⟨hc',hd,hcd'⟩ := mem_offDiag.mp hcd
  change 2*a-b = 2*c-d at he
  have hac : a ≠ c := by
    intro hac
    have hbd : b = d := by
      rw [hac] at he
      linear_combination -he
    exact hne (Prod.ext hac hbd)
  exact ⟨a,ha,b,hb,c,hc',d,hd,hab',hcd',hac,he⟩

/-- Normalize the distinct centers of a reflection collision to zero and one. -/
theorem normalized {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)} (hc : B.card = 5)
    (hf : Prime019.ProgressionFree B) (hs : (Prime019.reflections B).card ≤ 21) :
    ∃ (C : Finset (ZMod p)) (z : ZMod p),
      C.card = 5 ∧ 0 ∈ C ∧ 1 ∈ C ∧ z ∈ C ∧ z+2 ∈ C ∧ z ≠ 0 ∧ z+2 ≠ 1 ∧
        Prime019.HasAffineShape C B := by
  obtain ⟨a,ha,b,hb,c,hc',d,hd,hab,hcd,hac,he⟩ := collision hc hf hs
  have hdiff : c-a ≠ 0 := sub_ne_zero.mpr hac.symm
  let scale := (c-a)⁻¹
  let shift := -(scale*a)
  let z := affine shift scale b
  let C := B.image (affine shift scale)
  have hscale : scale ≠ 0 := inv_ne_zero hdiff
  have hi := affine_inj shift hscale
  have ha0 : affine shift scale a = 0 := by simp [affine, shift]
  have hc1 : affine shift scale c = 1 := by
    have he' : scale*(c-a) = 1 := inv_mul_cancel₀ hdiff
    dsimp only [affine, shift]
    linear_combination he'
  have hd2 : affine shift scale d = z+2 := by
    have hcol : 2*affine shift scale a - affine shift scale b =
        2*affine shift scale c - affine shift scale d := by
      rw [affine_reflection, affine_reflection, he]
    rw [ha0,hc1] at hcol
    change affine shift scale d = affine shift scale b + 2
    linear_combination hcol
  refine ⟨C,z,?_,mem_image.mpr ⟨a,ha,ha0⟩,mem_image.mpr ⟨c,hc',hc1⟩,
    mem_image_of_mem _ hb,mem_image.mpr ⟨d,hd,hd2⟩,?_,?_,⟨shift,scale,hscale,rfl⟩⟩
  · simpa only [C, card_image_of_injective _ hi] using hc
  · intro hz
    exact hab (hi (ha0.trans hz.symm))
  · intro hz
    exact hcd (hi (hc1.trans (hd2.trans hz).symm))

end Anchors
