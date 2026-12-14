module

public import Dihedral014.Physical014
public import Dihedral014.Subgroup014

@[expose] public section

namespace Dihedral014

/-- A subgroup fibre may be any of the eleven cosets, including the subgroup itself. -/
def cosetSizes : Set ℕ := {k | ∃ S : Finset (DihedralGroup 121),
  S.card = k ∧ DihedralSquare.IsDifferenceBasis S ∧
    ∃ q : ZMod 11, ∀ i : ZMod 121, DihedralGroup.r i ∈ S ↔ red i = q}

theorem coset_minimum_from_failure (rejected : ∀ d, Normalized014.Missing d) :
    IsLeast cosetSizes 24 := by
  have coset : ∀ i : ZMod 121, DihedralGroup.r i ∈ physicalWitness ↔ red i = 0 := by
    decide +kernel
  refine ⟨⟨physicalWitness,by decide +kernel,witness_basis,0,coset⟩,?_⟩
  rintro k ⟨S,card,basis,q,hrot⟩
  have bound := lower k ⟨S,card,basis⟩
  have ne : k ≠ 23 := fun h => subgroup_bridge rejected S (card.trans h) q hrot basis
  omega

end Dihedral014
