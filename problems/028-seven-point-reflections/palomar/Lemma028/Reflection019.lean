module

public import Lemma028.FiveCatalogue
public import Lemma028.SixAssembly
public import Lemma028.SixCatalogue

@[expose] public section

namespace Reflection019

theorem six_rational_tight (A : Finset ℚ) : Tight A :=
  six_of_catalogue five_rigid Extension.catalogue_checked A

/-- Six distinct progression-free integers give at least 26 values of 2a−b. -/
theorem six_reflection_lower (A : Finset ℤ) (hc : A.card = 6) (hf : ProgressionFree A) :
    26 ≤ (reflections A).card :=
  (integer_bounds_of_tight (six_rational_tight _) hc hf).1

/-- The four displayed integer shapes describe all equality cases, with signed nonzero scale. -/
theorem six_reflection_equality (A : Finset ℤ) (hc : A.card = 6) (hf : ProgressionFree A) :
    (reflections A).card = 26 ↔ ∃ i : Fin 4, HasAffineShape A (extremalShape i) :=
  (integer_bounds_of_tight (six_rational_tight _) hc hf).2

end Reflection019
