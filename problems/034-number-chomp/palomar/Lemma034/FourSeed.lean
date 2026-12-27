module

public import Lemma034.BandWinner

@[expose] public section

namespace Chomp.Marks4
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {R A B E U : Pool} {d h N x y i j k a b p q r t z n w : Nat}
variable {P : Bool → Pool} {l : List Nat} {f v : Nat → Nat}

structure Quad where
  a : Nat
  b : Nat
  w : Nat
  k : Nat

def corner (Q : Quad) (i : Nat) :=
  i=Q.a ∨ i=Q.a+Q.w ∨ i=Q.b ∨ i=Q.b+Q.w

def opened (R : Pool) (d k : Nat) : Pool := fun i => i<d ∧ (R i ∨ i=k)

structure Regular (R U : Pool) (d h : Nat) (Q : Quad) (f : Nat → Nat) : Prop where
  size : 0<Q.w ∧ Q.a+Q.w<Q.b ∧ Q.b+Q.w≤h
  hole : Q.k<d ∧ ¬R Q.k
  usable : ∀ i, corner Q i → U i ∧ R (i+Q.k)
  inv : ∀ y, opened R d Q.k y → opened R d Q.k (f y) ∧ f (f y)=y
  same : ∀ u, u=0 ∨ u=Q.w → ∀ y, opened R d Q.k y →
    (R (Q.a+u+y) ↔ R (Q.b+u+f y))

structure Fits (R : Pool) (d h : Nat) (Q : Quad) (f : Nat → Nat) (z : Nat) : Prop where
  skip : ¬corner Q z
  diagonal : z≤h → link R z (Q.a+Q.k)
  outside : ∀ i, corner Q i → i≠Q.a → ¬link R z (i+Q.k)
  same : ∀ u, u=0 ∨ u=Q.w → ∀ y, opened R d Q.k y → R (Q.a+u+y) →
    (link R z (Q.a+u+y) ↔ link R z (Q.b+u+f y))
  strips : ∀ i, i<Q.w → (link R z (d+Q.a+i) ↔ link R z (d+Q.b+i))
  incidence : ∀ u, u=0 ∨ u=Q.w → (link R (Q.a+u) z ↔ link R (Q.b+u) z)

end Chomp.Marks4
