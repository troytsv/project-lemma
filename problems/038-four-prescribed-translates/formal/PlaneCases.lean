import PlaneBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod

/-! Boundary examples for the component. The integration only needs StablePlane. -/
namespace AbelianFour.Stability.Checks
open AbelianTriple Finset

private lemma away {G : Type*} [AddCommGroup G] [DecidableEq G] {t a b : G}
    (separate : a+a+a ≠ 0 ∨ b+b+b ≠ 0) :
    ¬ ∃ o p q, square t a b = square o p q ∧ Plane p q := by
  rintro ⟨o,p,q,e,pl⟩
  have triple (u : G) (hu : u ∈ square t a b) : u+u+u = o+o+o := by
    rw [e] at hu
    simp only [square,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rfl
    · rw [show o+p+(o+p)+(o+p) = o+o+o+(p+p+p) by abel,pl.a3,add_zero]
    · rw [show o+q+(o+q)+(o+q) = o+o+o+(q+q+q) by abel,pl.b3,add_zero]
    · rw [show o+p+q+(o+p+q)+(o+p+q) = o+o+o+(p+p+p)+(q+q+q) by abel,
          pl.a3,pl.b3,add_zero,add_zero]
  have zero (v : G) (hv : t+v ∈ square t a b) : v+v+v = 0 := by
    have h := (triple (t+v) hv).trans (triple t (by simp [square])).symm
    rw [show t+v+(t+v)+(t+v) = t+t+t+(v+v+v) by abel] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  exact separate.elim (fun ha => ha (zero a (by simp [square])))
    (fun hb => hb (zero b (by simp [square])))

/-- The horizontal line of changes is full at order four. -/
theorem four :
    let S : Finset (ZMod 4 × ZMod 3) := {(0,0),(1,0),(2,1),(3,1)}
    let a : ZMod 4 × ZMod 3 := (1,0)
    let b : ZMod 4 × ZMod 3 := (0,1)
    let T := square (1,2) a b
    (¬ ∃ t u v, T = square t u v ∧ Plane u v) ∧
    Free S ∧ Free T ∧ S.card = 4 ∧ T.card = 4 ∧ (sums S T).card = 10 ∧
    ((sums S T).filter fun z => (columns S T z).card = 1).card = 4 ∧
    ((sums S T).filter fun z => (columns S T z).card = 3).card = 0 ∧
    (∀ j : ZMod 4, (j,0) ∈ edges S b) ∧
    (edges S b).card = 8 ∧ (edges (edges S b) a).card = 4 := by
  dsimp only
  refine ⟨away (.inl (by decide +kernel)),?_⟩
  dsimp only [Free, square, edges, columns, sums]
  repeat' apply And.intro
  all_goals decide +kernel

/-- The long axis is second. A triple really occurs. -/
theorem five :
    let S : Finset (ZMod 3 × ZMod 5) := {(0,0),(1,0),(0,1)}
    let a : ZMod 3 × ZMod 5 := (1,0)
    let b : ZMod 3 × ZMod 5 := (0,1)
    let T := square (2,4) a b
    (¬ ∃ t u v, T = square t u v ∧ Plane u v) ∧
    Free S ∧ Free T ∧ S.card = 3 ∧ T.card = 4 ∧ (sums S T).card = 8 ∧
    ((sums S T).filter fun z => (columns S T z).card = 1).card = 5 ∧
    ((sums S T).filter fun z => (columns S T z).card = 3).card = 1 ∧
    (edges S a).card = 4 ∧ (edges (edges S a) b).card = 6 := by
  dsimp only
  refine ⟨away (.inr (by decide +kernel)),?_⟩
  dsimp only [Free, square, edges, columns, sums]
  repeat' apply And.intro
  all_goals decide +kernel

/-- Rows free only of progressions with three distinct labels can have
zero excess and no exceptional plane. All shifts still pass the full test. -/
theorem lifted :
    let S : Finset (ZMod 6 × ZMod 3) :=
      {(1,0),(4,0),(2,0),(5,0),(0,1),(3,1),(0,2),(3,2)}
    let a : ZMod 6 × ZMod 3 := (1,0)
    let b : ZMod 6 × ZMod 3 := (0,1)
    let T := square 0 a b
    (¬ ∃ t u v, T = square t u v ∧ Plane u v) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x = z) ∧
    ¬ Free S ∧ Free T ∧ S.card = 8 ∧ T.card = 4 ∧ (sums S T).card = 16 ∧
    (∀ z ∈ sums S T, (columns S T z).card = 2) ∧
    (edges (edges S b) a).card = 0 := by
  dsimp only
  refine ⟨away (.inl (by decide +kernel)),?_⟩
  dsimp only [Free, square, edges, columns, sums]
  repeat' apply And.intro
  all_goals decide +kernel

end AbelianFour.Stability.Checks
