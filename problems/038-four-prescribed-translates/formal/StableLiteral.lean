import StablePhysical
import FourTrap

/-! The first test includes elements of order two in the ambient group.
The second loses the expansion if repeated endpoints are ignored in S. -/
namespace AbelianFour.Stability.Literal
open AbelianTriple

theorem cyclic :
    let S : Finset (ZMod 14) := {0,13,10}
    let T : Finset (ZMod 14) := {0,1,4,6}
    Free S ∧ Free T ∧ Separate T ∧ S.card = 3 ∧ T.card = 4 ∧
    (sums S T).card = 10 ∧ (layer S T 1).card = 9 ∧
    (layer S T 3).card = 1 ∧ (0 : ZMod 14) ∈ layer S T 3 := by
  intro S T
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [S,T,Free,Separate]
  all_goals decide +kernel

set_option maxHeartbeats 1800000 in
theorem repeated :
    let S : Finset (ZMod 6 × ZMod 3) :=
      {(2,0),(5,0),(4,0),(1,0),(0,1),(3,1),(0,2),(3,2)}
    let T : Finset (ZMod 6 × ZMod 3) := {(0,0),(2,0),(0,1),(5,1)}
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x=y ∨ x=z ∨ y=z) ∧
    ¬ Free S ∧ Free T ∧ Separate T ∧
    S.card = 8 ∧ T.card = 4 ∧ (sums S T).card = 16 ∧
    24*(sums S T).card < 49*S.card := by
  intro S T
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [S,T,Free,Separate]
  all_goals decide +kernel

end AbelianFour.Stability.Literal
