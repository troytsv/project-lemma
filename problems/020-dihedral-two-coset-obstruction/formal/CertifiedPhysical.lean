import PhysicalProfiles
import OneOverlapProfileNormalize020
import OneOverlapLeaf020

namespace OneOverlap020

open scoped BigOperators

private theorem normalize_admissible_profiles {p a b : ℕ} [Fact p.Prime]
    (α β : ZMod p → ℕ) (cert : AdmissibleProfiles a b α β) :
    ∃ α' β' : ZMod p → ℕ, AdmissibleProfiles a b α' β' ∧
      ∀ j : ZMod p, j ≠ 0 → α' j ≤ α' 1 := by
  obtain ⟨u, hmax, haSym, hbSym, haZero, hbZero, haMass, hbMass, hc, hr⟩ :=
    ProfileNormalization.normalize_centered_profiles α β (a+b) cert.alpha_symmetric
      cert.beta_symmetric cert.mixed cert.rotation_parity
  exact ⟨ProfileNormalization.dilate u α, ProfileNormalization.dilate u β,
    ⟨haMass.trans cert.alpha_mass, hbMass.trans cert.beta_mass,
      ProfileNormalization.bounded_dilate u α p cert.alpha_bound,
      ProfileNormalization.bounded_dilate u β p cert.beta_bound, haSym, hbSym,
      (congrArg (· % 2) haZero).trans cert.alpha_zero_mod_two,
      (congrArg (· % 2) hbZero).trans cert.beta_zero_mod_two, hc, hr⟩, hmax⟩

def SearchedWords {p : ℕ} [Fact p.Prime] (a : ℕ) (domain : ℕ → Prop) : Prop :=
  ∀ α : ZMod p → ℕ, (∑ j, α j) = a → (∀ j, α (-j) = α j) →
    (∀ j : ZMod p, j ≠ 0 → α j ≤ α 1) → domain (Radix.encode α)

def WordDomainRejects (p a b : ℕ) (domain : ℕ → Prop) : Prop :=
  ∀ x, domain x → ∀ y < Radix.modulus p,
    (x : ZMod (Radix.modulus p)) * y = 1 → Radix.leafPass p a b x y = false

theorem no_admissible_profiles_of_word_domain_rejects {p a b : ℕ} [Fact p.Prime]
    (hp : 2 < p) (hsmall : b < p*p) (domain : ℕ → Prop)
    (hcomplete : SearchedWords (p := p) a domain) (hreject : WordDomainRejects p a b domain)
    (α β : ZMod p → ℕ) (cert : AdmissibleProfiles a b α β) : False := by
  obtain ⟨α', β', h, hmax⟩ := normalize_admissible_profiles α β cert
  have hdomain : domain (Radix.encode α') := hcomplete α' h.alpha_mass h.alpha_symmetric hmax
  have hcongr := Radix.mul_modEq_one α' β' h.mixed
  have hbounded : Radix.encode β' < Radix.modulus p :=
    Radix.encode_lt_modulus_of_mass β' h.beta_bound (h.beta_mass ▸ hsmall)
  have hinverse : (Radix.encode α' : ZMod (Radix.modulus p)) * Radix.encode β' = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hcongr
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have hnd : ¬ 2 ∣ p := fun hd => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have htwo : (2 : ZMod p) ≠ 0 := (ZMod.isUnit_prime_of_not_dvd Nat.prime_two hnd).ne_zero
  have hpass := Radix.leafPass_of_checked_inverse hp α' β' a b (Radix.encode β')
    h.alpha_bound h.beta_bound h.beta_symmetric h.beta_mass hsmall h.mixed hcongr hbounded
    (fun z => by
      have hz : (z + z) / (2 : ZMod p) = z := by
        apply (div_eq_iff htwo).mpr
        rw [mul_two]
      simpa only [profileConvolution, hz] using h.rotation_parity (z + z))
  rw [hreject _ hdomain _ hbounded hinverse] at hpass
  exact Bool.noConfusion hpass

theorem no_physical_one_overlap_of_word_domain_rejects {p a b : ℕ} [Fact p.Prime]
    (hp : 2 < p) (hsize : Odd (a+b)) (hproduct : a*b = p*p+1) (hsmall : b < p*p)
    (domain : ℕ → Prop) (hcomplete : SearchedWords (p := p) a domain)
    (hreject : WordDomainRejects p a b domain)
    (S : Finset (DihedralGroup (p*p))) (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹ = g)
    (split : ((BasisSpan014.rotations S).card = a ∧ (BasisSpan014.reflections S).card = b) ∨
      ((BasisSpan014.rotations S).card = b ∧ (BasisSpan014.reflections S).card = a)) : False := by
  obtain ⟨α,β,h⟩ := profiles_of_physical_one_overlap ((Fact.out : p.Prime).odd_of_ne_two hp.ne')
    hsize hproduct S cover split
  exact no_admissible_profiles_of_word_domain_rejects hp hsmall domain hcomplete hreject α β h

#print axioms no_physical_one_overlap_of_word_domain_rejects

end OneOverlap020
