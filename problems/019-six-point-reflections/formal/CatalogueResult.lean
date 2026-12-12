import Models
import CatalogueBridge
import CatalogueSound

namespace IntegerLift
open Finset

/-- Exactly the affine copies of the released integer catalogue qualify at large primes. -/
theorem catalogue_iff {p : ℕ} [Fact p.Prime] (hp : 81 < p) (B : Finset (ZMod p)) :
    (B.card = 5 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a+c=2*b → a=b) ∧
      ((B ×ˢ B).image (fun q => 2*q.1-q.2)).card ≤ 21) ↔
      ∃ b ∈ Reflection019.fiveCatalogue, ∃ t d : ZMod p, d ≠ 0 ∧
        B = (b.toFinset.image (fun n : ℤ => (n : ZMod p))).image (fun w => t+d*w) := by
  constructor
  · rintro ⟨hc,hf,hs⟩
    have h27 : 27 < p := by omega
    obtain ⟨M,hM,hfM,heq⟩ := five_model h27 B hc hf hs
    have hsM : (Modular019.reflections M).card ≤ 21 := (heq hp).le.trans hs
    obtain ⟨b,hb,hshape⟩ := CatalogueBridge.modular_type (p:=p) h27 hM.1 hfM hsM hM.2.2.1
    exact ⟨b,hb,Prime019.shape_trans (Prime019.shape_symm hM.2.2.2) hshape⟩
  · rintro ⟨b,hb,hshape⟩
    exact CatalogueSound.qualifies_of_shape hp hb hshape

/-- Every low-score physical six-set has a deletion in the released five-point catalogue. -/
theorem six_catalogue {p : ℕ} [Fact p.Prime] (hp : 81 < p) (A : Finset (ZMod p))
    (hc : A.card=6) (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c=2*b → a=b)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 26) :
    ∃ z ∈ A, ∃ b ∈ Reflection019.fiveCatalogue, ∃ t d : ZMod p, d ≠ 0 ∧
      A.erase z = (b.toFinset.image (fun n : ℤ => (n : ZMod p))).image (fun w => t+d*w) := by
  obtain ⟨z,hz,hdel⟩ := Modular019.physical_deletion A hc hf hs
  refine ⟨z,hz,(catalogue_iff hp (A.erase z)).mp ⟨?_,?_,hdel⟩⟩
  · rw [card_erase_of_mem hz, hc]
  · exact Modular019.progressionFree_mono (erase_subset z A) hf

#print axioms catalogue_iff
#print axioms six_catalogue
end IntegerLift
