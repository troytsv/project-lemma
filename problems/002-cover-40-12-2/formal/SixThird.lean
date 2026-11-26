import SixThirdChecked
import SixThirdLeaf

/-! Exclusion of the third normalized exact-six doubled configuration. -/
namespace CoverForty.SixThird

open Finset Incidence SmallCore

set_option maxRecDepth 100000 in
private theorem root_eq : state 60 = ⟨[],rootPool⟩ := by decide +kernel

theorem exclude_if_complete {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T) : False := by
  have no := program_sound boundary_refuted actions state program checked 60 (by decide)
  rw [root_eq] at no
  exact no (root_possible full cov slots realizes all)

theorem exclude {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (exactSix : (ElevenCore.doubledTypes B).card = 6) : False := by
  apply exclude_if_complete full cov slots realizes
  let D := (univ : Finset (Fin 6)).image core
  have inside : D ⊆ ElevenCore.doubledTypes B := by
    intro T ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have shape : ∀ j, (core j).card = 4 := by decide +kernel
    have ne : slots (j,false) ≠ slots (j,true) := by
      intro eq
      have bad := congrArg Prod.snd (slots.injective eq)
      cases bad
    exact ElevenCore.mem_doubledTypes.mpr
      ⟨shape j,slots (j,false),slots (j,true),ne,realizes j false,realizes j true⟩
  have inj : Function.Injective core := by unfold Function.Injective; decide +kernel
  have cd : D.card = 6 := by simp [D,card_image_of_injective _ inj]
  have equals := eq_of_subset_of_card_le inside (by rw [cd,exactSix])
  intro T ht
  obtain ⟨j,_,e⟩ := mem_image.mp (equals.symm ▸ ht : T ∈ D)
  exact ⟨j,e⟩

#print axioms exclude

end CoverForty.SixThird
