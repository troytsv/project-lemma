module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace DihedralSpec

/-- Attainable sizes of a subset whose quotients cover the entire finite group. -/
def BasisSizes (G : Type*) [Group G] : Set ℕ :=
  {k | ∃ S : Finset G, S.card = k ∧ ∀ g : G, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g}

end DihedralSpec
