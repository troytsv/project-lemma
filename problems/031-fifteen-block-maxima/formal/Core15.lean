import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

open Finset

namespace Stars15

abbrev Site := Fin 15
abbrev Edge := Finset Site
abbrev Family := Finset Edge

def star (A : Family) (x : Site) : Family := A.filter (fun p => x ∈ p)
def deg (A : Family) (x : Site) := (star A x).card
def freq (A : Family) (x y : Site) := deg (star A x) y
def lost (A : Family) (x : Site) : ℕ :=
  ∑ y ∈ (univ.erase x), (freq A x y - 1)
def extra (p q : Edge) : ℕ := if p = q then 0 else (p ∩ q).card - 1
def ordered (A : Family) : ℕ := ∑ p ∈ A, ∑ q ∈ A, extra p q

noncomputable def load (A : Family) (w : Edge → ℝ) (x : Site) : ℝ :=
  ∑ p ∈ star A x, w p

end Stars15
