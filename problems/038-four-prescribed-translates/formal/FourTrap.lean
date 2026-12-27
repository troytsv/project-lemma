import FourLiteral
import Mathlib.Data.Finset.Union

/-! The two centers can themselves pass the full progression test even when
their images in the quotient form a forbidden progression. -/
namespace AbelianFour.Literal
open AbelianTriple

abbrev Mixed := ZMod 6 × ZMod 3

/-- The two cosets differ by an element of order two in the quotient,
    although the two chosen centers differ by an element of order six. -/
theorem center_trap :
    let a : Mixed := (2,0)
    let b : Mixed := (0,1)
    let Z : Finset Mixed := {0,(1,0)}
    let S := Z.biUnion fun z => ({z+a,z-a,z+b,z-b} : Finset Mixed)
    let T := square 0 a b
    Free Z ∧ Free T ∧ Z.card = 2 ∧
    (∀ x ∈ Z, ∀ y ∈ Z, InH a b (x-y) → x=y) ∧ ¬ QuotFree Z a b ∧
    S.card = 8 ∧ T.card = 4 ∧ (sums S T).card = 16 ∧
    (2,0) ∈ S ∧ (5,0) ∈ S ∧ ((2,0) : Mixed) + (2,0) = ((5,0) : Mixed) + (5,0) ∧
    ¬ Free S := by
  intro a b Z S T
  have u : (2,0) ∈ S := by dsimp only [S,Z,a,b]; decide +kernel
  have v : (5,0) ∈ S := by dsimp only [S,Z,a,b]; decide +kernel
  have same : ((2,0) : Mixed) + (2,0) = ((5,0) : Mixed) + (5,0) := by decide +kernel
  have bad : ¬ QuotFree Z a b := by
    have h : 0 ∈ Z := by dsimp only [Z]; decide +kernel
    have i : (1,0) ∈ Z := by dsimp only [Z]; decide +kernel
    have r : InH a b ((0:Mixed)+0-((1,0)+(1,0))) := by
      dsimp only [a,b,InH,Arm]; decide +kernel
    have t : ¬ InH a b (0-((1,0):Mixed)) := by
      dsimp only [a,b,InH,Arm]; decide +kernel
    exact fun q => t (q _ h _ i _ h r).1
  refine ⟨?_,?_,?_,?_,bad,?_,?_,?_,u,v,same,fun p =>
    (show ((2,0) : Mixed) ≠ (5,0) by decide +kernel) (p _ u _ v _ u same).1⟩
  all_goals dsimp only [S,T,Z,a,b,Free,QuotFree,InH,Arm,square]
  all_goals decide +kernel

end AbelianFour.Literal
