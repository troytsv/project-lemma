module

public import Dihedral007.Problem007

@[expose] public section

namespace Dihedral014
open DihedralGroup

def physicalWitness : Finset (DihedralGroup 121) :=
  {r 0, r 11, r 22, r 33, r 44, r 55, r 66, r 77, r 88, r 99, r 110,
   sr 4, sr 22, sr 23, sr 28, sr 31, sr 35, sr 43, sr 57, sr 63, sr 73, sr 79, sr 80, sr 82}

/-- For target g, the certificate supplies b with both b and g*b in the witness.
For a rotation, zero denotes the identity and every positive entry denotes sr j. -/
private def rotationPartners : List Nat :=
  [4,23,82,31,35,28,28,35,31,31,73,
   0,35,35,57,43,73,80,22,23,43,43,
   57,80,28,82,57,31,63,57,73,35,63,
   0,57,57,79,80,73,43,63,63,73,4,
   79,4,4,82,79,80,73,73,4,57,82,
   0,79,79,80,63,82,22,4,22,22,23,
   0,28,4,28,22,23,31,31,35,79,28,
   35,82,31,22,23,4,35,43,43,22,23,
   0,31,4,43,28,35,4,31,57,4,57,
   35,22,23,4,4,63,57,28,43,22,23,
   0,63,22,23,28,22,23,31,28,80,22]

private def partner : DihedralGroup 121 → DihedralGroup 121
  | r i =>
    let j := rotationPartners[i.val]?.getD 0
    if j = 0 then r 0 else sr j
  | sr i =>
    let byResidue : List Nat := [22,23,35,80,4,82,28,73,63,31,43]
    sr (byResidue[i.val % 11]?.getD 0)

private theorem rotation_partners : ∀ i : ZMod 121,
    partner (r i) ∈ physicalWitness ∧ r i * partner (r i) ∈ physicalWitness := by
  decide +kernel

private theorem reflection_partners : ∀ i : ZMod 121,
    partner (sr i) ∈ physicalWitness ∧ sr i * partner (sr i) ∈ physicalWitness := by
  decide +kernel

theorem witness_basis : DihedralSquare.IsDifferenceBasis physicalWitness := by
  intro g
  have h : partner g ∈ physicalWitness ∧ g * partner g ∈ physicalWitness := by
    cases g with
    | r i => exact rotation_partners i
    | sr i => exact reflection_partners i
  exact ⟨g * partner g,h.2,partner g,h.1,by simp⟩

theorem upper : 24 ∈ DihedralSpec.BasisSizes (DihedralGroup 121) :=
  ⟨physicalWitness, by decide +kernel, witness_basis⟩

theorem lower (k : ℕ) (hk : k ∈ DihedralSpec.BasisSizes (DihedralGroup 121)) : 23 ≤ k :=
  DihedralSquare.odd_prime_lower_bound 11 (by decide) (by decide) k hk

theorem interval :
    23 ≤ sInf (DihedralSpec.BasisSizes (DihedralGroup 121)) ∧
    sInf (DihedralSpec.BasisSizes (DihedralGroup 121)) ≤ 24 :=
  ⟨lower _ (Nat.sInf_mem ⟨24,upper⟩), Nat.sInf_le upper⟩

end Dihedral014
