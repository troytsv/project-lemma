module

public import Proof.Channels

@[expose] public section

namespace Thin.Loss
open Fold

def signed (u : Bool) : Int := if u then 1 else -1
def hits (t v : Int) := 0<v ∧ (t+1=v ∨ v+1=t)
def outer (r d x : Int) := x≤r+d-2 ∨ 2*r+2≤x

/-- Only the marks in the two outside column intervals are asserted to
    have both neighbours outside the middle rows. -/
def ink (r d a : Int) (p : Dot) :=
    0≤p.1 ∧ p.1≤r ∧ 0≤p.2 ∧ p.2<r+d ∧ outer r d (col r a p)

/-- Positive visit numbers. A zero label at an exterior site means that
    the path omitted that site. No extra endpoint assumption is made. -/
structure Board (r d a : Int) where
  hr : 3≤r
  hd : d=1 ∨ d=2
  ha : 0≤a ∧ a≤1
  mark : Dot → Int
  aux : Dot → Int
  pos : ∀ ⦃p⦄, ink r d a p → 0<mark p
  mi : ∀ ⦃p q⦄, ink r d a p → ink r d a q → mark p=mark q → p=q
  ai : ∀ ⦃p q⦄, Key r (r+d) p → Key r (r+d) q → 0<aux p → aux p=aux q → p=q
  leg : ∀ ⦃p q⦄, ink r d a p → Key r (r+d) q → hits (mark p) (aux q) → Leg r a p q
  step : ∀ ⦃p⦄, ink r d a p → ∀ u, ∃ q, Key r (r+d) q ∧ 0<aux q ∧ aux q=mark p+signed u

/-- An integer rectangle with its upper bounds omitted. -/
def rect (row col height width : Int) (p : Dot) :=
  row≤p.1 ∧ p.1<row+height ∧ col≤p.2 ∧ p.2<col+width

end Thin.Loss
