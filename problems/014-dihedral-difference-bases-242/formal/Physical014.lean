import Problem007

namespace Dihedral014
open DihedralGroup

def physicalWitness : Finset (DihedralGroup 121) :=
  {r 0, r 11, r 22, r 33, r 44, r 55, r 66, r 77, r 88, r 99, r 110,
   sr 4, sr 22, sr 23, sr 28, sr 31, sr 35, sr 43, sr 57, sr 63, sr 73, sr 79, sr 80, sr 82}

private theorem witness_quotients :
    (physicalWitness ×ˢ physicalWitness).image (fun z => z.1 * z.2⁻¹) = Finset.univ := by
  decide +kernel

theorem witness_basis : DihedralSquare.IsDifferenceBasis physicalWitness := by
  intro g
  have hg : g ∈ (physicalWitness ×ˢ physicalWitness).image (fun z => z.1 * z.2⁻¹) := by
    rw [witness_quotients]
    exact Finset.mem_univ _
  obtain ⟨⟨x,y⟩, hm, hxy⟩ := Finset.mem_image.mp hg
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  exact ⟨x,hx,y,hy,hxy⟩

theorem upper : 24 ∈ DihedralSpec.BasisSizes (DihedralGroup 121) :=
  ⟨physicalWitness, by decide +kernel, witness_basis⟩

theorem lower (k : ℕ) (hk : k ∈ DihedralSpec.BasisSizes (DihedralGroup 121)) : 23 ≤ k :=
  DihedralSquare.odd_prime_lower_bound 11 (by decide) (by decide) k hk

theorem interval :
    23 ≤ sInf (DihedralSpec.BasisSizes (DihedralGroup 121)) ∧
    sInf (DihedralSpec.BasisSizes (DihedralGroup 121)) ≤ 24 :=
  ⟨lower _ (Nat.sInf_mem ⟨24,upper⟩), Nat.sInf_le upper⟩

end Dihedral014
