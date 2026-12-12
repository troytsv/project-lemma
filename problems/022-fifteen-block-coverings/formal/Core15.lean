import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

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

structure Model where
  s : Family
  w : Edge → ℝ
  hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  hw : ∀ p ∈ s, 0 ≤ w p
  hm : 81 ≤ ∑ p ∈ s, w p
  hc : ∀ x, load s w x ≤ 24

namespace Model
variable (z : Model)
def F := z.s.filter (fun p => p.card = 4)
def G := z.s.filter (fun p => 4 < p.card)
noncomputable def D (A : Family) : ℝ := ∑ p ∈ A, (5-z.w p)
noncomputable def slack (x : Site) := 24 - load z.s z.w x
noncomputable def S : ℝ := ∑ x, z.slack x
noncomputable def highCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ z.G, (extra p q : ℝ) * z.w q
noncomputable def repeatCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, (extra p q : ℝ) * z.w q
end Model
end Stars15
