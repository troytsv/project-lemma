import TwentySampleCube
import TwentySampleRelabel

namespace CoverForty.TwentySample.Cube338
open Finset Incidence SmallCore BranchPrice

private def source : Fin 2 → ℕ := ![588,1076]
private def col : Fin 2 → (Block → Block) :=
  ![![0,3,4,1,2,5,6,7,9,8,10,11,12,13,14],![0,3,4,5,6,1,2,7,9,10,8,11,12,13,14]]
private def line : Fin 2 → (Fin 5 → Fin 5) := ![![0,2,1,3,4],![0,2,3,1,4]]

private noncomputable def perm {n : ℕ} (f : Fin n → Fin n) (inj : Function.Injective f) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)

private theorem transfer {M : Prefix} (model : SampleModel 4 firstFour M) (k : Fin 2) :
    maskRow (source k) ∉ M.toFinset := by
  let e := perm (col k) ((by decide +kernel : ∀ i : Fin 2, Function.Injective (col i)) k)
  let σ := perm (line k) ((by decide +kernel : ∀ i : Fin 2, Function.Injective (line i)) k)
  have fix (j : Fin 5) : move e (maskRow (firstFour j)) = maskRow (firstFour (σ j)) := by
    rw [move,map_eq_image]
    exact (by decide +kernel : ∀ i : Fin 2, ∀ j : Fin 5,
      (maskRow (firstFour j)).image (col i) = maskRow (firstFour (line i j))) k j
  have colors := (by decide +kernel : ∀ i : Fin 2, ∀ j : Fin 5, marked 4 (line i j) ↔ marked 4 j) k
  have eq : move e (maskRow (source k)) = chosen := by
    rw [move,map_eq_image]
    exact (by decide +kernel : ∀ i : Fin 2, (maskRow (source i)).image (col i) = chosen) k
  intro ht
  apply excluded (model_move model e σ fix colors)
  exact eq ▸ Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
    ⟨maskRow (source k),Multiset.mem_toFinset.mp ht,rfl⟩)

theorem three_excluded {M : Prefix} (model : SampleModel 4 firstFour M) :
    ∀ m ∈ ([338,588,1076] : List ℕ), maskRow m ∉ M.toFinset := by
  intro m hm
  obtain rfl | rfl | rfl := (by simpa using hm : m = 338 ∨ m = 588 ∨ m = 1076)
  · exact excluded model
  · exact transfer model 0
  · exact transfer model 1

#print axioms three_excluded
end CoverForty.TwentySample.Cube338
