module

public import Init

@[expose] public section

/- A numerical semigroup, ordered by the differences it contains. -/


namespace Chomp.Numbers

abbrev Pool := Nat → Prop

def above (S : Pool) (x y : Nat) := ∃ z, S z ∧ y=x+z
def remove (S A : Pool) (x : Nat) : Pool := fun y => A y ∧ ¬above S x y
def apery (S : Pool) (m : Nat) := remove S S m
def safe (A : Pool) (x : Nat) := A x ∧ x≠0

structure Numerical (S : Pool) (m : Nat) : Prop where
  zero : S 0
  add : ∀ {x y}, S x → S y → S (x+y)
  basic : safe S m
  least : ∀ {x}, safe S x → m ≤ x
  tail : ∃ c, ∀ z, c ≤ z → S z

end Chomp.Numbers
