/-
One central square per matrix entry. Every step along one of the chosen
diagonals also has a canonical corner witness, indexed by the initial
central square in the forward orientation of that strand.
-/
module

public import Proof.Lozenge

@[expose] public section

namespace Thin.Gem
open ThinWrap

def matrix (r : Int) (p : V) := 0 ≤ p.1 ∧ p.1 ≤ r ∧ 0 ≤ p.2 ∧ p.2 ≤ r

def source (r : Int) (p : V) : Prop :=
  if r%2=0 then p.1<r ∧ p.2<r
  else if (p.1+p.2)%2=0 then p.1<r else p.2<r

def ahead (r : Int) (p : V) : V :=
  if r%2=0 then (p.1+1,p.2+1)
  else if (p.1+p.2)%2=0 then (p.1+1,p.2+1-2*(p.1%2))
    else (p.1+2*(p.2%2)-1,p.2+1)

inductive Node where
  | base (p : V)
  | via (p : V)
  | port (a : Int) (p : V)
  deriving DecidableEq

def sigma (r a : Int) (p : V) : Int :=
  (a + r + p.1/2 + p.2/2 + p.1%2)%2

def boundary (r : Int) (p : V) : Prop :=
  p.1=0 ∨ p.1=2*r ∨ p.2=0 ∨ p.2=2*r

def leave (r a : Int) (p : V) : V :=
  if p.1%2=0 then (r-p.1/2,p.2/2+1-sigma r a p)
  else (p.1/2+1-sigma r a p,r-p.2/2)

def exitAt (r a : Int) (p q : V) := boundary r p ∧ leave r a p=q

def link (r : Int) : Node → Node → Prop
  | .base p, .via q | .via q, .base p => p=q ∨ p=ahead r q
  | .base p, .port a q | .port a q, .base p => exitAt r a q p
  | .port a p, .port b q => a=b ∧ diag p q
  | _, _ => False

theorem link.symm {r : Int} {x y : Node} (l : link r x y) : link r y x := by
  cases x <;> cases y <;> try exact l
  exact ⟨l.1.symm, l.2.flip⟩

def panels (r a : Int) (p : V) := (a=0 ∨ a=1) ∧ site r p

def allowed (r : Int) : Node → Prop
  | .base p => matrix r p
  | .via p => matrix r p ∧ source r p
  | .port a p => panels r a p

end Thin.Gem
