module

public import Latin011.ShortfallTables

@[expose] public section

namespace LatinFullKernel.Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem ac0 : ∀ i : Fin 49, corr 0 i = ∑ r ∈ Finset.range 96, wave 0 r * wave 0 ((r+i.val)%96) := by decide +kernel

private theorem ac1 : ∀ i : Fin 49, corr 1 i = ∑ r ∈ Finset.range 96, wave 1 r * wave 1 ((r+i.val)%96) := by decide +kernel

private theorem ac2 : ∀ i : Fin 49, corr 2 i = ∑ r ∈ Finset.range 96, wave 2 r * wave 2 ((r+i.val)%96) := by decide +kernel

private theorem ac3 : ∀ i : Fin 49, corr 3 i = ∑ r ∈ Finset.range 96, wave 3 r * wave 3 ((r+i.val)%96) := by decide +kernel

private theorem ac4 : ∀ i : Fin 49, corr 4 i = ∑ r ∈ Finset.range 96, wave 4 r * wave 4 ((r+i.val)%96) := by decide +kernel

private theorem ac5 : ∀ i : Fin 49, corr 5 i = ∑ r ∈ Finset.range 96, wave 5 r * wave 5 ((r+i.val)%96) := by decide +kernel

private theorem ac6 : ∀ i : Fin 49, corr 6 i = ∑ r ∈ Finset.range 96, wave 6 r * wave 6 ((r+i.val)%96) := by decide +kernel

private theorem ac7 : ∀ i : Fin 49, corr 7 i = ∑ r ∈ Finset.range 96, wave 7 r * wave 7 ((r+i.val)%96) := by decide +kernel

private theorem ac8 : ∀ i : Fin 49, corr 8 i = ∑ r ∈ Finset.range 96, wave 8 r * wave 8 ((r+i.val)%96) := by decide +kernel

private theorem ac9 : ∀ i : Fin 49, corr 9 i = ∑ r ∈ Finset.range 96, wave 9 r * wave 9 ((r+i.val)%96) := by decide +kernel

theorem correlation_checked (k : Fin 10) (i : Fin 49) : corr k i = ∑ r ∈ Finset.range 96, wave k r * wave k ((r+i.val)%96) := by
  fin_cases k
  · exact ac0 i
  · exact ac1 i
  · exact ac2 i
  · exact ac3 i
  · exact ac4 i
  · exact ac5 i
  · exact ac6 i
  · exact ac7 i
  · exact ac8 i
  · exact ac9 i

private theorem row0 : ∀ j : Fin 49, 48 * height 0 j ≤ denom * max 0 (32 - 0 - (j.val : ℤ)) := by decide +kernel

private theorem row1 : ∀ j : Fin 49, 48 * height 1 j ≤ denom * max 0 (32 - 1 - (j.val : ℤ)) := by decide +kernel

private theorem row2 : ∀ j : Fin 49, 48 * height 2 j ≤ denom * max 0 (32 - 2 - (j.val : ℤ)) := by decide +kernel

private theorem row3 : ∀ j : Fin 49, 48 * height 3 j ≤ denom * max 0 (32 - 3 - (j.val : ℤ)) := by decide +kernel

private theorem row4 : ∀ j : Fin 49, 48 * height 4 j ≤ denom * max 0 (32 - 4 - (j.val : ℤ)) := by decide +kernel

private theorem row5 : ∀ j : Fin 49, 48 * height 5 j ≤ denom * max 0 (32 - 5 - (j.val : ℤ)) := by decide +kernel

private theorem row6 : ∀ j : Fin 49, 48 * height 6 j ≤ denom * max 0 (32 - 6 - (j.val : ℤ)) := by decide +kernel

private theorem row7 : ∀ j : Fin 49, 48 * height 7 j ≤ denom * max 0 (32 - 7 - (j.val : ℤ)) := by decide +kernel

private theorem row8 : ∀ j : Fin 49, 48 * height 8 j ≤ denom * max 0 (32 - 8 - (j.val : ℤ)) := by decide +kernel

private theorem row9 : ∀ j : Fin 49, 48 * height 9 j ≤ denom * max 0 (32 - 9 - (j.val : ℤ)) := by decide +kernel

private theorem row10 : ∀ j : Fin 49, 48 * height 10 j ≤ denom * max 0 (32 - 10 - (j.val : ℤ)) := by decide +kernel

private theorem row11 : ∀ j : Fin 49, 48 * height 11 j ≤ denom * max 0 (32 - 11 - (j.val : ℤ)) := by decide +kernel

private theorem row12 : ∀ j : Fin 49, 48 * height 12 j ≤ denom * max 0 (32 - 12 - (j.val : ℤ)) := by decide +kernel

private theorem row13 : ∀ j : Fin 49, 48 * height 13 j ≤ denom * max 0 (32 - 13 - (j.val : ℤ)) := by decide +kernel

private theorem row14 : ∀ j : Fin 49, 48 * height 14 j ≤ denom * max 0 (32 - 14 - (j.val : ℤ)) := by decide +kernel

private theorem row15 : ∀ j : Fin 49, 48 * height 15 j ≤ denom * max 0 (32 - 15 - (j.val : ℤ)) := by decide +kernel

private theorem row16 : ∀ j : Fin 49, 48 * height 16 j ≤ denom * max 0 (32 - 16 - (j.val : ℤ)) := by decide +kernel

private theorem row17 : ∀ j : Fin 49, 48 * height 17 j ≤ denom * max 0 (32 - 17 - (j.val : ℤ)) := by decide +kernel

private theorem row18 : ∀ j : Fin 49, 48 * height 18 j ≤ denom * max 0 (32 - 18 - (j.val : ℤ)) := by decide +kernel

private theorem row19 : ∀ j : Fin 49, 48 * height 19 j ≤ denom * max 0 (32 - 19 - (j.val : ℤ)) := by decide +kernel

private theorem row20 : ∀ j : Fin 49, 48 * height 20 j ≤ denom * max 0 (32 - 20 - (j.val : ℤ)) := by decide +kernel

private theorem row21 : ∀ j : Fin 49, 48 * height 21 j ≤ denom * max 0 (32 - 21 - (j.val : ℤ)) := by decide +kernel

private theorem row22 : ∀ j : Fin 49, 48 * height 22 j ≤ denom * max 0 (32 - 22 - (j.val : ℤ)) := by decide +kernel

private theorem row23 : ∀ j : Fin 49, 48 * height 23 j ≤ denom * max 0 (32 - 23 - (j.val : ℤ)) := by decide +kernel

private theorem row24 : ∀ j : Fin 49, 48 * height 24 j ≤ denom * max 0 (32 - 24 - (j.val : ℤ)) := by decide +kernel

private theorem row25 : ∀ j : Fin 49, 48 * height 25 j ≤ denom * max 0 (32 - 25 - (j.val : ℤ)) := by decide +kernel

private theorem row26 : ∀ j : Fin 49, 48 * height 26 j ≤ denom * max 0 (32 - 26 - (j.val : ℤ)) := by decide +kernel

private theorem row27 : ∀ j : Fin 49, 48 * height 27 j ≤ denom * max 0 (32 - 27 - (j.val : ℤ)) := by decide +kernel

private theorem row28 : ∀ j : Fin 49, 48 * height 28 j ≤ denom * max 0 (32 - 28 - (j.val : ℤ)) := by decide +kernel

private theorem row29 : ∀ j : Fin 49, 48 * height 29 j ≤ denom * max 0 (32 - 29 - (j.val : ℤ)) := by decide +kernel

private theorem row30 : ∀ j : Fin 49, 48 * height 30 j ≤ denom * max 0 (32 - 30 - (j.val : ℤ)) := by decide +kernel

private theorem row31 : ∀ j : Fin 49, 48 * height 31 j ≤ denom * max 0 (32 - 31 - (j.val : ℤ)) := by decide +kernel

private theorem row32 : ∀ j : Fin 49, 48 * height 32 j ≤ denom * max 0 (32 - 32 - (j.val : ℤ)) := by decide +kernel

private theorem row33 : ∀ j : Fin 49, 48 * height 33 j ≤ denom * max 0 (32 - 33 - (j.val : ℤ)) := by decide +kernel

private theorem row34 : ∀ j : Fin 49, 48 * height 34 j ≤ denom * max 0 (32 - 34 - (j.val : ℤ)) := by decide +kernel

private theorem row35 : ∀ j : Fin 49, 48 * height 35 j ≤ denom * max 0 (32 - 35 - (j.val : ℤ)) := by decide +kernel

private theorem row36 : ∀ j : Fin 49, 48 * height 36 j ≤ denom * max 0 (32 - 36 - (j.val : ℤ)) := by decide +kernel

private theorem row37 : ∀ j : Fin 49, 48 * height 37 j ≤ denom * max 0 (32 - 37 - (j.val : ℤ)) := by decide +kernel

private theorem row38 : ∀ j : Fin 49, 48 * height 38 j ≤ denom * max 0 (32 - 38 - (j.val : ℤ)) := by decide +kernel

private theorem row39 : ∀ j : Fin 49, 48 * height 39 j ≤ denom * max 0 (32 - 39 - (j.val : ℤ)) := by decide +kernel

private theorem row40 : ∀ j : Fin 49, 48 * height 40 j ≤ denom * max 0 (32 - 40 - (j.val : ℤ)) := by decide +kernel

private theorem row41 : ∀ j : Fin 49, 48 * height 41 j ≤ denom * max 0 (32 - 41 - (j.val : ℤ)) := by decide +kernel

private theorem row42 : ∀ j : Fin 49, 48 * height 42 j ≤ denom * max 0 (32 - 42 - (j.val : ℤ)) := by decide +kernel

private theorem row43 : ∀ j : Fin 49, 48 * height 43 j ≤ denom * max 0 (32 - 43 - (j.val : ℤ)) := by decide +kernel

private theorem row44 : ∀ j : Fin 49, 48 * height 44 j ≤ denom * max 0 (32 - 44 - (j.val : ℤ)) := by decide +kernel

private theorem row45 : ∀ j : Fin 49, 48 * height 45 j ≤ denom * max 0 (32 - 45 - (j.val : ℤ)) := by decide +kernel

private theorem row46 : ∀ j : Fin 49, 48 * height 46 j ≤ denom * max 0 (32 - 46 - (j.val : ℤ)) := by decide +kernel

private theorem row47 : ∀ j : Fin 49, 48 * height 47 j ≤ denom * max 0 (32 - 47 - (j.val : ℤ)) := by decide +kernel

private theorem row48 : ∀ j : Fin 49, 48 * height 48 j ≤ denom * max 0 (32 - 48 - (j.val : ℤ)) := by decide +kernel

theorem vertices (i j : Fin 49) : 48 * height i j ≤ denom * max 0 (32 - (i.val : ℤ) - (j.val : ℤ)) := by
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j
  · exact row8 j
  · exact row9 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j
  · exact row14 j
  · exact row15 j
  · exact row16 j
  · exact row17 j
  · exact row18 j
  · exact row19 j
  · exact row20 j
  · exact row21 j
  · exact row22 j
  · exact row23 j
  · exact row24 j
  · exact row25 j
  · exact row26 j
  · exact row27 j
  · exact row28 j
  · exact row29 j
  · exact row30 j
  · exact row31 j
  · exact row32 j
  · exact row33 j
  · exact row34 j
  · exact row35 j
  · exact row36 j
  · exact row37 j
  · exact row38 j
  · exact row39 j
  · exact row40 j
  · exact row41 j
  · exact row42 j
  · exact row43 j
  · exact row44 j
  · exact row45 j
  · exact row46 j
  · exact row47 j
  · exact row48 j

theorem diagonals : ∀ i : Fin 32, height i (31 - i.val) + height (i.val+1) (32 - i.val) ≤ 0 := by decide +kernel

theorem meshBounds : MeshBounds := ⟨vertices, diagonals⟩

end LatinFullKernel.Data
