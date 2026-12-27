module

public import Proof.Address

@[expose] public section
namespace Thin.Gem
open ThinWrap

def tipA (r : Int) : V := (3*r,if r%2=0 then 2*r+1 else r-1)
def tipB (r : Int) : V := (2*r+1,3*r)

/-- Toggle both exterior coordinates. The two possible steps to a
    neighbour exchange their row and column magnitudes. -/
def twin (r : Int) (x : V) : V :=
  (x.1+(2*r+1), if x.2<r then x.2+(2*r+1) else x.2-(2*r+1))

def spare (r : Int) (p : V) := twin r (stair r p)
def validKey (r : Int) (p : V) := matrix r p ∧ source r p
def usable (r : Int) (p : V) := validKey r p ∧ spare r p ≠ tipA r ∧ spare r p ≠ tipB r

def avoid (r : Int) (v : V) := v.1≤2*r ∨ medial r v.2

def indexPoint (r : Int) (p : V) : V :=
  if r%2=1 ∧ p.2=r-1 then
    if p.1%2=0 then (r,p.1) else (p.1,r)
  else p

def below (r : Int) (p : V) := 0≤p.1 ∧ p.1<r ∧ 0≤p.2 ∧ p.2<r

end Thin.Gem
