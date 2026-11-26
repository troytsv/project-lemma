import PencilCenter
import PencilRows

namespace CoverForty.PencilRows
open Finset Incidence

/-- At most seven physical low points outside the common block use any specified
petal symbol. Repeated patterns and undersized blocks are allowed. -/
theorem symbol_load_le_seven {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (rays : ∀ j, row B (anch j) = ray j) (k : Fin 4) (a : Fin 3) :
    ((low B \ B 0) ∩ B (petal k a)).card ≤ 7 := by
  classical
  let W := low B \ B 0
  let S := W ∩ B (petal k a)
  obtain ⟨_,words,rows,_⟩ := physical_words cap cov anch rays
  let fullword (x : Point) : Word := if h : x ∈ W then words ⟨x,h⟩ else fun _ => 0
  have repr (x : Point) (hx : x ∈ S) : row B x = wordRow (fullword x) := by
    have h := (mem_inter.mp hx).1
    simpa only [fullword,dite_eq_left h] using rows ⟨x,h⟩
  let labels : Fin 3 × Fin 3 ↪ Block := ⟨fun p => petal (k.succAbove p.1) p.2, by
    intro x y h
    have eq := @petal_inj (k.succAbove x.1,x.2) (k.succAbove y.1,y.2) h
    have left : k.succAbove x.1 = k.succAbove y.1 := congrArg Prod.fst eq
    have right : x.2 = y.2 := congrArg (fun t : Fin 4 × Fin 3 => t.2) eq
    exact Prod.ext (Fin.succAbove_right_injective left) right⟩
  by_contra! big
  apply PencilCenter.no_shared_block_family S big (row B) (petal k a) labels
    (fun x j => fullword x (k.succAbove j))
  · intro p same
    have eq := @petal_inj (k.succAbove p.1,p.2) (k,a) same
    exact Fin.succAbove_ne _ _ (congrArg Prod.fst eq)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hx).2⟩
  · intro x hx j
    rw [repr x hx]
    exact mem_image_of_mem _ (mem_univ (k.succAbove j))
  · intro x hx
    have lo : x ∈ low B := (mem_sdiff.mp (mem_inter.mp hx).1).1
    have total := row_budget cap cov x
    rw [(mem_filter.mp lo).2] at total
    have sub : S.erase x ⊆ univ.erase x := erase_subset_erase x (subset_univ _)
    have bound := sum_le_sum_of_subset (f := excess B x) sub
    have num : ∑ y ∈ S.erase x, excess B x y ≤ 5 := by omega
    have eq (y : Point) : ((row B x ∩ row B y).card : ℤ) - 1 = (excess B x y : ℤ) := by
      have pos := positive_hits cov x y
      change (hits B x y : ℤ) - 1 = ((hits B x y - 1 : ℕ) : ℤ)
      omega
    simp only [eq,← Nat.cast_sum]
    exact_mod_cast num

#print axioms symbol_load_le_seven
end CoverForty.PencilRows
