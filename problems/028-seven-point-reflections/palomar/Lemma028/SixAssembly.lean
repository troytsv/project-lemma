module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019

/-- Assemble the deletion and line-extension theorems on physical sets. -/
theorem six_of_catalogue
    (five : ∀ {B : Finset ℚ}, B.card = 5 → ProgressionFree B → (reflections B).card ≤ 21 →
      ∃ b ∈ fiveCatalogue, HasAffineShape B (asRational b.toFinset))
    (lines : ∀ {b : List ℤ}, b ∈ fiveCatalogue → Extension.checkBase b = true)
    (A : Finset ℚ) : Tight A := by
  intro hc hf hs
  obtain ⟨z,hz,hsmall⟩ := exists_five_small hc hf hs
  have hcard : (A.erase z).card = 5 := by rw [Finset.card_erase_of_mem hz,hc]
  have hfree := progressionFree_mono (Finset.erase_subset z A) hf
  obtain ⟨b,hb,t,d,hd,he⟩ := five hcard hfree hsmall
  have hset : A = insert z ((asRational b.toFinset).image (affine t d)) := by
    rw [← he,Finset.insert_erase hz]
  exact tight_of_affine (affineShape_insert hd hset)
    (Extension.tight_base (lines hb) ((z-t)/d)) hc hf hs

theorem integer_bounds_of_tight {A : Finset ℤ} (ht : Tight (asRational A))
    (hc : A.card = 6) (hf : ProgressionFree A) :
    26 ≤ (reflections A).card ∧
      ((reflections A).card = 26 ↔ ∃ i : Fin 4, HasAffineShape A (extremalShape i)) := by
  unfold Tight at ht
  simp only [card_asRational,progressionFree_cast_rat,card_reflections_cast_rat] at ht
  constructor
  · by_contra! h
    have := (ht hc hf (Nat.le_of_lt h)).1
    omega
  · constructor
    · intro h
      obtain ⟨_,i,hi⟩ := ht hc hf h.le
      exact ⟨i,(extremalShape_cast_rat_iff A i).mp hi⟩
    · rintro ⟨i,hi⟩
      exact (hasAffineShape_extremal_spec hi).2.2

end Reflection019
