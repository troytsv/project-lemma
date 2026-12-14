module

public import FivePoint004.FiveSmall
public import FivePoint004.FiveReflectionChecked
public import FivePoint004.Critical

@[expose] public section

namespace FivePoint

private theorem template_one : TemplateOne := by
  intro p _ hp x y B hcard hfree
  have h := normalizedOne hp x y (offdiag B) hcard hfree
    (fun a ha b hb hab => mem_offdiag.mpr ⟨a, ha, b, hb, hab, rfl⟩)
  rw [card_reflected_of_progressionFree B hfree, hcard]
  omega

private theorem template_two : TemplateTwo := by
  intro p _ hp x y B hcard hfree
  have h := normalizedTwo hp x y (offdiag B) hcard hfree
    (fun a ha b hb hab => mem_offdiag.mpr ⟨a, ha, b, hb, hab, rfl⟩)
  rw [card_reflected_of_progressionFree B hfree, hcard]
  omega

theorem all_prime_reflection_bound (p : ℕ) [Fact p.Prime]
    (B : Finset (ZMod p)) (hc : B.card = 5) (hf : SparseSpec.progressionFree B) :
    (if p = 17 then 16 else 17) ≤ (SparseSpec.reflected B).card := by
  by_cases hp : p < 29
  · exact reflection_ge_on_small_prime hp B hc hf
  have hi : p ≠ 17 := by omega
  simpa [hi] using reflection_ge_seventeen template_one template_two (by omega) B hc hf

theorem reflection_bound_at_least_nineteen (p : ℕ) [Fact p.Prime] (hp : 19 ≤ p)
    (B : Finset (ZMod p)) (hc : B.card = 5) (hf : SparseSpec.progressionFree B) :
    17 ≤ (SparseSpec.reflected B).card := by
  have hi : p ≠ 17 := by omega
  simpa [hi] using all_prime_reflection_bound p B hc hf

theorem all_prime_excluded_endpoint (p : ℕ) [Fact p.Prime]
    (A B : Finset (ZMod p)) (hcard : B.card = 5) (hsize : A.card + 2*B.card ≤ p+1)
    (hcrit : (SparseSpec.restricted A B).card = A.card+B.card-2) :
    (SparseSpec.sums A B).card ≠ p-1 := by
  intro htop
  have ordinary : SparseSpec.sums A B = SparseCritical.ordinarySum A B := by
    ext z
    simp [SparseSpec.sums, SparseCritical.ordinarySum]
    grind
  have restricted : SparseSpec.restricted A B = SparseCritical.restrictedSum A B := by
    ext z
    simp [SparseSpec.restricted, SparseCritical.restrictedSum]
    grind
  rw [ordinary] at htop
  rw [restricted] at hcrit
  obtain ⟨hf, hr⟩ := SparseCritical.top_structure A B (by omega) hcrit hsize htop
  have hs : SparseSpec.progressionFree B := by
    intro a ha d hb hc
    have he : a + (a + d + d) = (a + d) + (a + d) := by abel
    have h := hf a ha (a+d) hb (a+d+d) hc he
    exact add_left_cancel (show a+d = a+0 by simpa using h.symm)
  have reflect : SparseSpec.reflected B = SparseCritical.fullReflections B := by
    ext z
    simp [SparseSpec.reflected, SparseCritical.fullReflections]
    grind
  rw [← reflect] at hr
  have hl := all_prime_reflection_bound p B hcard hs
  split at hl <;> omega

end FivePoint

#print axioms FivePoint.all_prime_reflection_bound
#print axioms FivePoint.all_prime_excluded_endpoint
#print axioms FivePoint.sharp_at_seventeen
#print axioms FivePoint.sharp_at_nineteen
#print axioms FivePoint.sharp_at_twenty_three
