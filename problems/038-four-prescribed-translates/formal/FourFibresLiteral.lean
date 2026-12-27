import FourFibres
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

/-! Two occupied cosets, with the translated shifts from fibres_lit.py.
    Only the axes, the two centers and individual points need computation. -/
namespace AbelianFour.FibreChecks
open AbelianTriple Fibre

/-- The quotient progression 0,d,0 lifts to the rows (0,1),(3,1),(0,1).
    The sum count alone cannot enforce the full progression condition. -/
theorem even_control :
    let a : ZMod 6 × ZMod 3 := (2,0)
    let b : ZMod 6 × ZMod 3 := (0,1)
    let d : ZMod 6 × ZMod 3 := (3,0)
    let Z : Finset (ZMod 6 × ZMod 3) := {0,d}
    let S := crossesAt Z a b
    let T := square (1,2) a b
    S.card = 8 ∧ T.card = 4 ∧ Free T ∧ (sums S T).card = 16 ∧
    ¬ QuotFree Z a b ∧ ¬ QuotFree S a b ∧ ¬ Free S ∧
    (0,1) ∈ S ∧ (3,1) ∈ S ∧
    ((0,1) : ZMod 6 × ZMod 3) ≠ (3,1) ∧
    ((0,1) : ZMod 6 × ZMod 3) + (0,1) = ((3,1) : ZMod 6 × ZMod 3) + (3,1) := by
  intro a b d Z S T
  have pl : Plane a b := by
    dsimp only [a,b]
    constructor <;> decide +kernel
  have hd : CentersDistinct Z a b := by
    dsimp only [CentersDistinct,Z,d,a,b,InH,Arm]
    decide +kernel
  have n : Z.card = 2 := by dsimp only [Z,d]; decide +kernel
  have h0 : 0 ∈ Z := by dsimp only [Z,d]; decide +kernel
  have hdZ : d ∈ Z := by dsimp only [Z,d]; decide +kernel
  have bad : ¬ QuotFree Z a b := by
    intro q
    have h : InH a b (0+0-(d+d)) := Or.inl (by dsimp only [d]; decide +kernel)
    have off : ¬ InH a b (0-d) := by dsimp only [a,b,d,InH,Arm]; decide +kernel
    exact off (q 0 h0 d hdZ 0 h0 h).1
  refine ⟨(crosses_card Z pl hd).trans (by rw [n]),square_card (1,2) pl,
    square_free (1,2) pl,(crosses_sums Z (1,2) pl hd).trans (by rw [n]),bad,
    fun q => bad ((centers_quotient Z pl).mp q),
    fun f => bad ((centers_free Z pl hd).mp f),?_,?_,?_,?_⟩
  · exact mem_crossesAt.mpr ⟨0,h0,by dsimp only [Arm,a,b]; decide +kernel⟩
  · exact mem_crossesAt.mpr ⟨d,hdZ,by dsimp only [Arm,a,b,d]; decide +kernel⟩
  · decide +kernel
  · decide +kernel

/-- With quotient of order three the two occupied cosets pass the full test. -/
theorem odd_control :
    let a : ZMod 9 × ZMod 3 := (3,0)
    let b : ZMod 9 × ZMod 3 := (0,1)
    let Z : Finset (ZMod 9 × ZMod 3) := {0,(1,0)}
    let S := crossesAt Z a b
    let T := square (7,2) a b
    S.card = 8 ∧ T.card = 4 ∧ Free T ∧ (sums S T).card = 16 ∧
    QuotFree Z a b ∧ QuotFree S a b ∧ Free S := by
  intro a b Z S T
  have pl : Plane a b := by
    dsimp only [a,b]
    constructor <;> decide +kernel
  have hd : CentersDistinct Z a b := by
    dsimp only [CentersDistinct,Z,a,b,InH,Arm]
    decide +kernel
  have n : Z.card = 2 := by dsimp only [Z]; decide +kernel
  have q : QuotFree Z a b := by
    intro x hx y hy z hz
    simp only [Z,Finset.mem_insert,Finset.mem_singleton] at hx hy hz
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
      dsimp only [InH,Arm,a,b] <;> decide +kernel
  exact ⟨(crosses_card Z pl hd).trans (by rw [n]),square_card (7,2) pl,
    square_free (7,2) pl,(crosses_sums Z (7,2) pl hd).trans (by rw [n]),q,
    (centers_quotient Z pl).mpr q,(centers_free Z pl hd).mpr q⟩

end AbelianFour.FibreChecks
