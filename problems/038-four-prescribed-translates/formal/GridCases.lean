import FourGrid
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod

/-! Local replay controls. The integration needs FourGrid alone. -/

namespace AbelianFour.GridChecks
open AbelianTriple

/-- A Type 0 instance for the stock exact-type checker. -/
theorem checked (G : Type) [AddCommGroup G] (S : Finset G) (a b : G)
    (ap : Free S) (ne : S.Nonempty) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (ab : a ≠ b) (anb : a ≠ -b) (a2 : a+a ≠ 0) (b2 : b+b ≠ 0)
    (parity : EvenSquare S a b) : Plane a b ∧ Crosses S a b :=
  grid ap ne a0 b0 ab anb a2 b2 parity

/-- Audit the fields of the only structure in the contract in both directions. -/
theorem fields {G : Type*} [AddCommGroup G] (a b : G) :
    Plane a b ↔ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0 := by
  constructor
  · exact fun p => ⟨p.a0, p.b0, p.ab, p.anb, p.a3, p.b3⟩
  · rintro ⟨a0,b0,ab,anb,a3,b3⟩
    exact ⟨a0,b0,ab,anb,a3,b3⟩

/-- Dropping the nonzero double loses the conclusion. Interchange axes
to get the same obstruction for the other double. -/
theorem four :
    let S : Finset (ZMod 4) := {0,1}
    let a : ZMod 4 := 1
    let b : ZMod 4 := 2
    let T := square 0 a b
    Free S ∧ S.Nonempty ∧ T.card = 4 ∧
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ b ≠ -a ∧ a+a ≠ 0 ∧ b+b = 0 ∧
    EvenSquare S a b ∧ EvenSquare S b a ∧ a+a+a ≠ 0 ∧ b+b+b ≠ 0 ∧
    (sums S T).card = 2*S.card ∧ ¬ Free T := by
  dsimp only [Free, EvenSquare, Finset.Nonempty, square]
  repeat' apply And.intro
  all_goals decide +kernel

/-- Without freeness of the rows, a whole line has the required parity and
cardinality even for free shifts with both doubles nonzero. -/
theorem line :
    let S : Finset (ZMod 3 × ZMod 4) := {(0,0),(1,0),(2,0)}
    let a : ZMod 3 × ZMod 4 := (1,0)
    let b : ZMod 3 × ZMod 4 := (0,1)
    let T := square 0 a b
    ¬ Free S ∧ Free T ∧ S.Nonempty ∧ T.card = 4 ∧
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a ≠ 0 ∧ b+b ≠ 0 ∧
    EvenSquare S a b ∧ b+b+b ≠ 0 ∧ (sums S T).card = 2*S.card := by
  dsimp only [Free, EvenSquare, Finset.Nonempty, square]
  repeat' apply And.intro
  all_goals decide +kernel

/-- A translated cross and square with a nonzero two-torsion component
in both centers. The sums omit precisely the stated point in their layer. -/
theorem eighteen :
    let S : Finset (ZMod 3 × ZMod 3 × ZMod 2) :=
      {(2,1,1),(0,1,1),(1,2,1),(1,0,1)}
    let a : ZMod 3 × ZMod 3 × ZMod 2 := (1,0,0)
    let b : ZMod 3 × ZMod 3 × ZMod 2 := (0,1,0)
    let T := square (1,1,1) a b
    S.card = 4 ∧ T.card = 4 ∧ Free S ∧ Free T ∧ S.Nonempty ∧
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a ≠ 0 ∧ b+b ≠ 0 ∧
    EvenSquare S a b ∧ (sums S T).card = 8 ∧ (1,1,0) ∉ sums S T := by
  dsimp only [Free, EvenSquare, Finset.Nonempty, square]
  repeat' apply And.intro
  all_goals decide +kernel

theorem live :
    let S : Finset (ZMod 3 × ZMod 3 × ZMod 2) :=
      {(2,1,1),(0,1,1),(1,2,1),(1,0,1)}
    let a : ZMod 3 × ZMod 3 × ZMod 2 := (1,0,0)
    let b : ZMod 3 × ZMod 3 × ZMod 2 := (0,1,0)
    Plane a b ∧ Crosses S a b := by
  obtain ⟨_,_,ap,_,ne,a0,b0,ab,anb,a2,b2,ev,_,_⟩ := eighteen
  exact grid ap ne a0 b0 ab anb a2 b2 ev

end AbelianFour.GridChecks
