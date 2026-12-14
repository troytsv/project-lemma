module

public import FourPoint003.Specification
public import FourPoint003.TopBand

@[expose] public section

namespace FourPointRestrictedSums

variable {p : ℕ}

theorem ordinarySum_eq_spec [NeZero p] (A B : Finset (ZMod p)) :
    ordinarySum A B = FourPointSpec.ordinarySum A B := by
  ext s
  simp only [ordinarySum, FourPointSpec.ordinarySum, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨b, hb, a, ha, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, h⟩⟩

theorem restrictedSum_eq_spec [NeZero p] (A B : Finset (ZMod p)) :
    restrictedSum A B = FourPointSpec.restrictedSum A B := by
  ext s
  simp only [restrictedSum, FourPointSpec.restrictedSum, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨b, hb, a, ⟨hne, ha⟩, h⟩ => ⟨a, ha, b, hb, hne, h⟩,
    fun ⟨a, ha, b, hb, hne, h⟩ => ⟨b, hb, a, ⟨hne, ha⟩, h⟩⟩

theorem reflectionSet_eq_spec [NeZero p] (B : Finset (ZMod p)) :
    reflectionSet B = FourPointSpec.reflections B := by
  ext s
  simp only [reflectionSet, FourPointSpec.reflections, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [← two_mul]
  constructor
  · rintro ⟨b, hb, c, ⟨hne, hc⟩, rfl⟩
    exact ⟨b, hb, c, hc, hne.symm, sub_add_cancel _ _⟩
  · rintro ⟨b, hb, c, hc, hne, h⟩
    exact ⟨b, hb, c, ⟨hne.symm, hc⟩, sub_eq_iff_eq_add.mpr h.symm⟩

theorem disjoint_reflectionSet_iff_spec (B : Finset (ZMod p)) :
    Disjoint B (reflectionSet B) ↔ FourPointSpec.noThreeTermProgression B := by
  rw [disjoint_reflectionSet_iff]
  constructor
  · intro h a ha b hb c hc heq
    by_contra hne
    have hac : 2 * b - a = c := by rw [two_mul, ← heq, add_sub_cancel_left]
    exact h b hb a ha hne (hac ▸ hc)
  · intro h b hb c hc hne hmem
    have heq : c + (2 * b - c) = b + b := by rw [add_comm, sub_add_cancel, two_mul]
    exact hne (h c hc b hb (2 * b - c) hmem heq)

end FourPointRestrictedSums
