import Incidence

namespace CoverForty.Incidence
open Finset

def relabel (B : Blocks) (e : Equiv.Perm Block) : Blocks := fun i => B (e.symm i)

theorem relabel_cov {B : Blocks} (cov : L14.CoversPairs B) (e : Equiv.Perm Block) :
    L14.CoversPairs (relabel B e) := by
  intro x y ne
  obtain ⟨i,hx,hy⟩ := cov x y ne
  exact ⟨e i,by simpa [relabel] using hx,by simpa [relabel] using hy⟩

theorem relabel_row (B : Blocks) (e : Equiv.Perm Block) (x : Point) :
    row (relabel B e) x = (row B x).map e.toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  constructor
  · intro hit
    have bx := (mem_filter.mp hit).2
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa [relabel] using bx⟩,rfl⟩
  · intro hit
    obtain ⟨i,hi,eq⟩ := mem_map.mp hit
    have ij := e.injective eq
    subst i
    exact mem_filter.mpr ⟨mem_univ _,by simpa [relabel] using (mem_filter.mp hi).2⟩

end CoverForty.Incidence
