import TracePrescription

/- At t = 3 every coordinate is prescribed. One letter can change a tie
   into two strict wins for the original coalition on its new descendant. -/
namespace ShortTrace.Boundary
set_option autoImplicit false

private def row (a b c d e : Fin 5) : Word 5 5 :=
  fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

local instance : DecidableEq (Word 5 5) :=
  fun a b => decidable_of_iff (∀ i, a i = b i)
    ⟨fun h => funext h, fun h i => congrFun h i⟩

def x := row 0 0 0 0 0
def u := row 0 1 1 1 1
def v := row 1 0 1 2 2
def w (d : Fin 5) := row 0 2 d 3 3
def family (d : Fin 5) : Code 5 5 := [x, u, v, w d, row 3 3 3 4 4, row 4 4 4 4 4]
def parents (d : Fin 5) : Code 5 5 := [u,v,w d]
def child (d : Fin 5) := row 0 0 d 1 2

/-- Use the uniform construction, including the empty complement. -/
theorem at_five : (family 2).Nodup ∧ Defeat (family 2) 3 x := by
  have nd : (family 2).Nodup := by decide +kernel
  have rep : Repeated (family 2) := by
    unfold Repeated Mark
    decide +kernel
  have lim : TwoMarks (family 2) := by
    unfold TwoMarks TwoSlots Mark
    decide +kernel
  refine ⟨nd,?_⟩
  apply common_exterior (n := 5) (q := 5) (t := 3) (x := x) (u := u) (v := v)
    (w := w 2) (a := 0) (b := 1) (c := 2) rfl (by decide) nd rep lim
  all_goals try unfold Mark
  all_goals decide +kernel

/-- In the second example the proposed private supplier is marked at c.
    Only this local obstruction disappears. -/
theorem compare :
    Desc (parents 2) (child 2) ∧ agree x (child 2) = 2 ∧
    (∀ y ∈ parents 2, agree y (child 2) = 2) ∧
    (family 1).Nodup ∧ Mark (family 1) (w 1) 2 ∧
    Desc (parents 1) (child 1) ∧ agree x (child 1) = 2 ∧
    agree u (child 1) = 3 ∧ agree v (child 1) = 3 ∧ agree (w 1) (child 1) = 2 := by
  unfold Desc Mark
  decide +kernel

end ShortTrace.Boundary
