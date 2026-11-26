import FivePackingAccepted
import FivePackingRoot

namespace CoverForty.FivePacking
open Finset SmallCore Incidence

/-- Under the exact doubled count, the five rows name every repeated low type.
This family has 132 possible singleton extensions and none supplies the ten
distinct low rows required by the physical incidence budget. -/
theorem exclude_first {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 5 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (exactFive : (ElevenCore.doubledTypes B).card = 5) : False := by
  have inj : Function.Injective core := by unfold Function.Injective; decide +kernel
  let known := (univ : Finset (Fin 5)).image core
  have count : known.card = 5 := by simp [known,card_image_of_injective _ inj]
  have sub : known ⊆ ElevenCore.doubledTypes B := by
    intro T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply ElevenCore.mem_doubledTypes.mpr
    refine ⟨(by decide +kernel : ∀ j, (core j).card = 4) i,
      slots (i,false),slots (i,true),?_,realizes i false,realizes i true⟩
    intro eq
    have clash := congrArg Prod.snd (slots.injective eq)
    simp at clash
  have same := eq_of_subset_of_card_le sub (exactFive.trans count.symm).le
  have all (T : Mask) (hT : T ∈ ElevenCore.doubledTypes B) : ∃ i, core i = T := by
    obtain ⟨i,_,assign⟩ := mem_image.mp (same.symm ▸ hT : T ∈ known)
    exact ⟨i,assign⟩
  have h := start_state full cov slots realizes all
  have es : (Exact.state 1494).chosen = [] := by decide +kernel
  have ep : (Exact.state 1494).live = firstPool := by decide +kernel
  exact Exact.root_refuted (by simpa only [es,ep] using h)

#print axioms exclude_first
end CoverForty.FivePacking
