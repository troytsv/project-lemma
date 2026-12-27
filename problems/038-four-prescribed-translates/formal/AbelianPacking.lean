import AbelianBound
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod

/-! # Two disjoint representatives per row -/
namespace AbelianTriple
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Double the index set, not the ambient group. A choice on the two
copies of every row is globally injective on row-copy pairs. -/
theorem two_representatives (S T : Finset G) (ap : Free S) (f : Free T) (n : T.card = 3) :
    ∃ g : {x // x ∈ S} × Fin 2 → G, Function.Injective g ∧
      ∀ z, ∃ t ∈ T, g z = z.1.val + t := by
  let R : {x // x ∈ S} × Fin 2 → Finset G := fun z => T.image (z.1.val + ·)
  suffices ∀ A : Finset ({x // x ∈ S} × Fin 2), A.card ≤ (A.biUnion R).card by
    obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp this
    refine ⟨g,inj,fun z => ?_⟩
    obtain ⟨t,ht,e⟩ := mem_image.mp (mem z)
    exact ⟨t,ht,e.symm⟩
  intro A
  let B := A.image fun z => z.1.val
  have sub : B ⊆ S := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.1.property
  have slots : A.card ≤ (B ×ˢ (univ : Finset (Fin 2))).card := by
    refine card_le_card_of_injOn (fun z => (z.1.val,z.2)) ?_ ?_
    · exact fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
    · intro z _ w _ eq
      obtain ⟨same,slot⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext same) slot
  have enough : sums B T ⊆ A.biUnion R := by
    intro y hy
    obtain ⟨x,hx,t,ht,e⟩ := mem_sums.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨t,ht,e⟩⟩
  calc
    A.card ≤ 2 * B.card := by simpa [mul_comm] using slots
    _ ≤ (sums B T).card := sum_bound B T (ap.subset sub) f n
    _ ≤ (A.biUnion R).card := card_le_card enough

end AbelianTriple
