import Rectangle

/-! Finite signed energy certificate used in the conventional nonconvexity argument. -/
open scoped BigOperators
namespace LatinVariation

def signedGrid : Fin 4 → Fin 4 → ℚ :=
  ![![1,-1,0,0], ![-1,1,0,0], ![0,0,-1,1], ![0,0,1,-1]]

def gridEnergy (w : Fin 4 → Fin 4 → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ u, ∑ v, w i j * w u v *
    abs ((|(i.val:ℚ)-u.val| + |(j.val:ℚ)-v.val|)/4 - 2/3)

theorem negative_grid :
    (∀ i, (∑ j, signedGrid i j) = 0) ∧ (∀ j, (∑ i, signedGrid i j) = 0) ∧
    gridEnergy signedGrid = -2/3 := by decide +kernel

end LatinVariation
