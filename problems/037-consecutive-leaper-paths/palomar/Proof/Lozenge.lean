module

public import Proof.PeelBox

@[expose] public section

namespace Thin.Gem
open ThinWrap Peel

def site (r : Int) (p : V) := 0 ≤ p.1 ∧ p.1 ≤ 2*r ∧ 0 ≤ p.2 ∧ p.2 ≤ 2*r ∧
  (p.1 + p.2)%2=1

def facet (r t : Int) (p : V) := site r p ∧
  (p.2 - p.1 = 2*t+1 ∨ p.2 - p.1 = 2*t+3)

def band (r : Int) (p : V) := site r p ∧ (p.2 - p.1=1 ∨ p.1 - p.2=1)

def top (t : Int) : V := (0, 2*t+1)
def far (r t : Int) : V := (2*r-2*t-1, 2*r)

end Thin.Gem
