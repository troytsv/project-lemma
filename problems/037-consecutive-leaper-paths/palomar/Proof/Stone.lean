module

public import Proof.Gems

@[expose] public section
namespace Thin.Gem
open ThinWrap

def centre (r : Int) (p : V) : V := (r+p.1,r+p.2)

def stair (r : Int) (p : V) : V :=
  let q := ahead r p
  (min p.1 q.1, min p.2 q.2 + if (p.1<q.1 ↔ p.2<q.2) then 2*r+1 else 0)

def side (r a : Int) (p : V) : V :=
  let s := if sigma r a p=1 then 2*r+1 else 0
  if p.1%2=0 then (r+p.1/2,p.2/2+s) else (p.1/2+s,r+p.2/2)

def within (r : Int) (p : V) := 0≤p.1 ∧ p.1≤3*r ∧ 0≤p.2 ∧ p.2≤3*r
def medial (r x : Int) := r≤x ∧ x≤2*r
def gap (a b d : Int) := a+d=b ∨ b+d=a
def hop (r : Int) (p q : V) :=
  (gap p.1 q.1 r ∧ gap p.2 q.2 (r+1)) ∨ (gap p.2 q.2 r ∧ gap p.1 q.1 (r+1))

def address (r : Int) : Node → V
  | .base p => centre r p
  | .via p => stair r p
  | .port a p => side r a p

end Thin.Gem
