import SixPackingModel

namespace CoverForty.SixPacking

open Finset Incidence

/-- An injective normalized list of the exact cardinality supplies all doubled labels. -/
theorem labels_complete {d : ℕ} (codes : Fin d → ℕ) {B : Blocks}
    (shape : ∀ j, (core codes j).card = 4) (inj : Function.Injective (core codes))
    (slots : Fin d × Bool ↪ Point) (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (count : (ElevenCore.doubledTypes B).card = d) :
    ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core codes j = T := by
  let D := (univ : Finset (Fin d)).image (core codes)
  have inside : D ⊆ ElevenCore.doubledTypes B := by
    intro T ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have ne : slots (j,false) ≠ slots (j,true) := by
      intro eq
      have bad := congrArg Prod.snd (slots.injective eq)
      cases bad
    exact ElevenCore.mem_doubledTypes.mpr
      ⟨shape j,slots (j,false),slots (j,true),ne,realizes j false,realizes j true⟩
  have cd : D.card = d := by simp [D,card_image_of_injective _ inj]
  have equal := eq_of_subset_of_card_le inside (by rw [cd,count])
  intro T ht
  obtain ⟨j,_,e⟩ := mem_image.mp (equal.symm ▸ ht : T ∈ D)
  exact ⟨j,e⟩

end CoverForty.SixPacking
