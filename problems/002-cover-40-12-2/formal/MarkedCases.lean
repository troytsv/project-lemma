import FiveBound
import MixedFiveMark
import FourColored
import ProfileExclusion

namespace CoverForty.CoreExtend
open Incidence

/-- A full covering realizes one of 8 + 8 + 6 explicitly marked layouts.
The permutations act only on the fifteen block labels. -/
theorem marked_cases {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) :
    ((ElevenCore.doubledTypes B).card = 2 ∧ ∃ R ∈ FiveOrbit.eightReps, ∃ τ,
        Nonempty (FiveOrbit.MixedFiveMark B 2 R τ)) ∨
    ((ElevenCore.doubledTypes B).card = 3 ∧ ∃ R ∈ FiveOrbit.eightReps, ∃ τ,
        Nonempty (FiveOrbit.MixedFiveMark B 3 R τ)) ∨
    ((ElevenCore.doubledTypes B).card = 4 ∧ ∃ R ∈ markedFour, ∃ τ : Equiv.Perm Block,
        ∃ p : Fin 5 ↪ Point, (∀ i, row (relabel B τ) (p i) = decode R i) ∧
          ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ i ≠ 4) := by
  have low := at_least_two_doubles full cov
  have high := full_doubled_types_le_four full cov
  have cases : (ElevenCore.doubledTypes B).card = 2 ∨
      (ElevenCore.doubledTypes B).card = 3 ∨ (ElevenCore.doubledTypes B).card = 4 := by omega
  rcases cases with h | h | h
  · exact Or.inl ⟨h,FiveOrbit.exact_two_marked full cov h⟩
  · exact Or.inr (Or.inl ⟨h,FiveOrbit.exact_three_marked full cov h⟩)
  · exact Or.inr (Or.inr ⟨h,exact_four_marked full cov h⟩)

#print axioms marked_cases
end CoverForty.CoreExtend
