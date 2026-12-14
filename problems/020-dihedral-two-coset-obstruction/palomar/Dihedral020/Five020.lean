module

public import Dihedral020.Physical020

@[expose] public section

namespace Two020
open Finset DihedralGroup

private def basis25 (side : Bool) : Finset (DihedralGroup 25) :=
  if side then
    {r 0, r 21, r 20, r 19, r 12, r 3, sr 0, sr 1, sr 5, sr 11, sr 15}
  else
    {r 0, r 24, r 20, r 14, r 10, sr 0, sr 4, sr 5, sr 6, sr 13, sr 22}

private theorem basis25_covers (side : Bool) :
    (basis25 side ×ˢ basis25 side).image (fun z => z.1 * z.2⁻¹) = Finset.univ := by
  cases side <;> decide +kernel

private theorem basis25_size (side : Bool) : (basis25 side).card = 11 := by
  cases side <;> decide +kernel

private theorem basis25_physical (side : Bool) :
    PhysicalTwoCosets (p := 5) (basis25 side) side := by
  cases side
  · unfold PhysicalTwoCosets
    decide +kernel
  · unfold PhysicalTwoCosets
    decide +kernel

/-- Each side can be the two-coset side in a sharp basis at five. -/
theorem exists_two_coset_basis_five (side : Bool) :
    ∃ S : Finset (DihedralGroup 25), S.card = 11 ∧
      (∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g) ∧ PhysicalTwoCosets (p := 5) S side := by
  refine ⟨basis25 side,basis25_size side,?_,basis25_physical side⟩
  intro g
  have hg : g ∈ (basis25 side ×ˢ basis25 side).image (fun z => z.1 * z.2⁻¹) := by
    rw [basis25_covers]
    exact Finset.mem_univ _
  obtain ⟨⟨x,y⟩, hm, hxy⟩ := Finset.mem_image.mp hg
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  exact ⟨x,hx,y,hy,hxy⟩

end Two020
