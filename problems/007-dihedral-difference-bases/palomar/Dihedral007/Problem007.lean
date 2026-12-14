module

public import Dihedral007.Obstruction
public import Dihedral007.Specification
public import Dihedral007.Split
public import Dihedral007.Tile

@[expose] public section

namespace DihedralSquare

theorem odd_prime_lower_bound (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (k : ℕ) (hk : k ∈ DihedralSpec.BasisSizes (DihedralGroup (p*p))) : 2*p+1 ≤ k := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : 2 < p := by
    obtain ⟨j,hj⟩ := ho
    have := hp.two_le
    omega
  by_contra! h
  obtain ⟨S,hc,hS⟩ := hk
  obtain ⟨A,B,hA,hB,ht,hr⟩ := split_of_card_le hp.pos hS (by omega)
  rcases DihedralTile.tile_coset A B hA hB ht with ha | hb
  · exact coset_obstruction htwo A B hA hB ht.2 hr ha
  · apply coset_obstruction htwo B A hB hA _ (fun d => (hr d).symm) hb
    intro d
    obtain ⟨⟨a,b⟩,hab⟩ := ht.2 d
    exact ⟨(b,a), by simpa only [add_comm] using hab⟩

theorem exact_order_98 : IsLeast (DihedralSpec.BasisSizes (DihedralGroup 49)) 15 := by
  obtain ⟨S,hc,hs⟩ := exists_differenceBasis_49
  refine ⟨⟨S,hc,hs⟩, ?_⟩
  intro k hk
  exact odd_prime_lower_bound 7 (by decide) (by decide) k hk

end DihedralSquare
