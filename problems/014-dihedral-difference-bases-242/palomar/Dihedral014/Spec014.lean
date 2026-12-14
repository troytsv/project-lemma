module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace Spec014

def HasSize (k : ℕ) :=
  ∃ S : Finset (DihedralGroup 121), S.card = k ∧
    ∀ g : DihedralGroup 121, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g

def lower := ∀ k : ℕ, HasSize k → 23 ≤ k
def upper := HasSize 24
def interval := 23 ≤ sInf {k : ℕ | HasSize k} ∧ sInf {k : ℕ | HasSize k} ≤ 24

end Spec014
