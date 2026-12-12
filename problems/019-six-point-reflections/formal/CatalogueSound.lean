import FiveStatistics
import NoWrap
import Physical

namespace CatalogueSound

open Finset

theorem qualifies_of_shape {p : ℕ} [Fact p.Prime] (hp : 81 < p)
    {b : List ℤ} {B : Finset (ZMod p)} (hb : b ∈ Reflection019.fiveCatalogue)
    (hB : Prime019.HasAffineShape B (b.toFinset.image (fun z : ℤ => (z : ZMod p)))) :
    B.card = 5 ∧ Prime019.ProgressionFree B ∧ (Prime019.reflections B).card ≤ 21 := by
  obtain ⟨_, _, _, _, hcard, hfree, hreflection, hbounds⟩ :=
    Reflection019.fiveCatalogue_member_spec hb
  have h27 : ∀ z ∈ b.toFinset, 0 ≤ z ∧ z ≤ 27 :=
    fun z hz => ⟨(hbounds z hz).1, (hbounds z hz).2.trans (by decide)⟩
  have hmodFree : Prime019.ProgressionFree (b.toFinset.image (fun z : ℤ => (z : ZMod p))) := by
    intro a ha m hm c hc he
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
    have hcast : ((u + w : ℤ) : ZMod p) = ((2 * v : ℤ) : ZMod p) := by
      simpa using he
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (u + w) (2 * v) p).mp hcast
    obtain ⟨hu₀, hu₂₄⟩ := hbounds u hu
    obtain ⟨hv₀, hv₂₄⟩ := hbounds v hv
    obtain ⟨hw₀, hw₂₄⟩ := hbounds w hw
    have hlt : (2 * v - (u + w)).natAbs < p := by
      rcases Int.natAbs_eq (2 * v - (u + w)) with h | h <;> omega
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hlt)
    exact congrArg (fun z : ℤ => (z : ZMod p)) (hfree u hu v hv w hw (by omega))
  obtain ⟨t, d, hd, rfl⟩ := hB
  refine ⟨?_, Prime019.free_image hd hmodFree, ?_⟩
  · rw [Finset.card_image_of_injective _ (Prime019.affine_inj t hd)]
    exact (NoWrap.card_eq (p := p) (by omega) h27).trans hcard
  · rw [Prime019.reflections_image, Finset.card_image_of_injective _ (Prime019.affine_inj t hd)]
    change (Modular019.reflections (b.toFinset.image (fun z : ℤ => (z : ZMod p)))).card ≤ 21
    rw [NoWrap.reflection_eq hp h27]
    exact hreflection

#print axioms qualifies_of_shape

end CatalogueSound
