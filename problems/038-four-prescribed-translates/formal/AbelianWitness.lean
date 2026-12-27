import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Prod

/-! # Sharp and adverse examples checked on the group operation itself -/
namespace AbelianTriple

/-- A sharp instance in a group with elements of order two. -/
theorem cyclic_equality :
    let A : Finset (ZMod 8) := {0,1,3}
    A.card = 3 ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y → x=y ∧ y=z) ∧
    ((A ×ˢ A).image fun p => p.1+p.2) = {0,1,2,3,4,6} ∧
    ((A ×ˢ A).image fun p => p.1+p.2).card = 6 := by
  decide +kernel

/-- Testing only progressions with three different entries would fail. -/
theorem weak_fails :
    let A : Finset (ZMod 2 × ZMod 2) := {(0,0),(1,0),(0,1)}
    A.card = 3 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y → x=z) ∧
    ¬ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y → x=y ∧ y=z) ∧
    ((A ×ˢ A).image fun p => p.1+p.2).card = 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- All twelve entries count, even when their collision pattern is not
realizable with three distinct integer shifts. -/
theorem ternary_equality :
    let S : Finset (ZMod 3 × ZMod 3) := {(1,0),(2,0),(0,1),(0,2)}
    let T : Finset (ZMod 3 × ZMod 3) := {(0,0),(1,0),(0,1)}
    S.card = 4 ∧ T.card = 3 ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y → x=y ∧ y=z) ∧
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → x=y ∧ y=z) ∧
    ((S ×ˢ T).image fun p => p.1+p.2).card = 8 ∧
    let a : ZMod 3 × ZMod 3 := (1,0)
    let b : ZMod 3 × ZMod 3 := (2,0)
    let c : ZMod 3 × ZMod 3 := (0,1)
    let d : ZMod 3 × ZMod 3 := (0,2)
    a+a=b ∧ c+c=d ∧ a+c=c+a ∧ b+a=d+c := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- With ordered columns 0,p,q, the four equalities in the preceding
example would collapse the last two columns over the integers. -/
theorem columns_collapse (a b c d p q : ℤ) (ab : a+p=b) (cd : c+q=d)
    (ac : a+q=c+p) (bd : b+p=d+q) : p=q := by
  omega

end AbelianTriple
