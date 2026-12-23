module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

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
