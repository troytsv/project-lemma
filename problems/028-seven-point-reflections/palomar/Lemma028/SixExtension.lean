module

public import Lemma028.Deletion
public import Lemma028.CollisionMass
public import Lemma028.IntLineCheck

@[expose] public section

namespace Reflection019
open Finset

/-- The bound and classification, restricted to sets with at most 26 reflections. -/
def Tight (A : Finset ℚ) : Prop :=
  A.card = 6 → ProgressionFree A → (reflections A).card ≤ 26 →
    (reflections A).card = 26 ∧ ∃ i : Fin 4, HasAffineShape A (asRational (extremalShape i))

theorem tight_of_affine {A B : Finset ℚ} (hab : HasAffineShape A B) (hb : Tight B) : Tight A := by
  obtain ⟨t,d,hd,rfl⟩ := hab
  unfold Tight
  rw [card_image_of_injective _ (affine_injective t hd), progressionFree_image_affine_iff _ _ hd,
    card_reflections_image_affine _ _ hd]
  intro hc hf hs
  obtain ⟨hr,i,hi⟩ := hb hc hf hs
  exact ⟨hr,i,affineShape_trans ⟨t,d,hd,rfl⟩ hi⟩

theorem tight_checked {xs : List ℤ} (h : lineCheck xs = true) : Tight (asRational xs.toFinset) := by
  unfold Tight
  simp only [card_asRational, progressionFree_cast_rat, card_reflections_cast_rat]
  intro hc hf hs
  rcases lineCheck_sound h with h|h|h|⟨hr,i,hi⟩
  · exact (h hc).elim
  · exact (h hf).elim
  · omega
  · exact ⟨hr,i,(extremalShape_cast_rat_iff _ i).mpr hi⟩

namespace Extension

/-- Only crossing parameters with enough coincident pairs need a six-point test.
The partition bounds organize the calculation. Completeness follows from multiplicity. -/
def checkBase (b : List ℤ) : Bool :=
  decide (26 < (laws b).toFinset.card ∧ (laws b).Nodup) &&
    massTest (fun t => lineCheck (sample b t)) ((laws b).length - 26) 9 (-432) 432 (rootBag (laws b))

theorem tight_base {b : List ℤ} (h : checkBase b = true) (z : ℚ) : Tight (lineSet b z) := by
  simp only [checkBase,Bool.and_eq_true,decide_eq_true_eq] at h
  intro hc hf hs
  obtain ⟨t,_,hz⟩ := coverage z h.1.1 hs
  have mass := crossing_mass h.1.2 hz hs
  have hn : 0 < (laws b).length - 26 := by
    have : (laws b).toFinset.card = (laws b).length := List.toFinset_card_of_nodup h.1.2
    have := h.1.1
    omega
  have samplePass := massTest_sound hn 9 (-432) 432 _ mass h.2
  have inverse : HasAffineShape (lineSet b z) (asRational (sample b t).toFinset) := by
    refine ⟨0,1/6,by norm_num,?_⟩
    rw [sample_image hz, Finset.image_image]
    have inv : (affine 0 (1/6) : ℚ → ℚ) ∘ affine 0 6 = id := by
      funext x
      simp only [Function.comp_apply,affine,zero_add,id_eq]
      ring
    rw [inv, Finset.image_id]
  exact tight_of_affine inverse (tight_checked samplePass) hc hf hs

end Extension
end Reflection019
