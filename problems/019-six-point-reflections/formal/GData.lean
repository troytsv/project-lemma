import ChartPhysical
import Phys2

open Finset ChartSolve

namespace Geo

/-- A point form evaluated on the integer cofactor vector of two rows. -/
def height (a r s : W) : ℤ :=
  a.1 * det r s + a.2.1 * numeratorX r s + a.2.2 * numeratorY r s

def opposite (a : W) : W := (-a.1, -a.2.1, -a.2.2)

def oneDiffs : Finset W :=
  {(0,0,0), (0,0,1), (0,1,-1), (0,1,0), (1,-1,0), (1,0,-1), (1,0,0),
    (2,0,0), (3,-1,0), (3,0,-1), (3,0,0)}

def twoDiffs : Finset W :=
  {(0,0,0), (0,0,1), (0,1,-1), (0,1,0), (1,-1,0), (1,0,-1), (1,0,0),
    (1,1,0), (2,0,0), (2,1,-1), (2,1,0)}

set_option maxRecDepth 30000 in
theorem one_covered : ∀ a ∈ ChartPhys.pts, ∀ b ∈ ChartPhys.pts,
    ChartPhys.sub a b ∈ oneDiffs ∨ opposite (ChartPhys.sub a b) ∈ oneDiffs := by decide +kernel

set_option maxRecDepth 30000 in
theorem two_covered : ∀ a ∈ Phys2.pts, ∀ b ∈ Phys2.pts,
    ChartPhys.sub a b ∈ twoDiffs ∨ opposite (ChartPhys.sub a b) ∈ twoDiffs := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem one_small : ∀ a ∈ oneDiffs, ∀ b ∈ oneDiffs, ∀ c ∈ oneDiffs,
    (height a b c).natAbs ≤ 3 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem two_small : ∀ a ∈ twoDiffs, ∀ b ∈ twoDiffs, ∀ c ∈ twoDiffs,
    (height a b c).natAbs ≤ 3 := by decide +kernel

end Geo
