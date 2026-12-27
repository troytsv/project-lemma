module

public import Lemma034.SlateCode

@[expose] public section

namespace Chomp.Sparse
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
def small (A B : Pool) (i : Nat) := i=0 ∨ A i ∨ B i

structure Range (R A B : Pool) (J h : Nat) : Prop where
  pos : 0<J
  endRow : h<26*J
  zero : R 0
  label : ∀ i, A i → R i ∧ 24*J<i ∧ i<26*J
  band : ∀ i, B i → 49*J<i ∧ i<51*J
  below : ∀ i, R i → i<54*J → small A B i
  full : ∀ i, 54*J≤i → R i

abbrev ext (R : Pool) (J : Nat) (Q : Quad) := opened R (54*J) Q.k

def rim (Q : Quad) (i : Nat) := i=Q.a ∨ i=Q.b

def quietAt (f : Nat → Nat) (c : Nat → Int) (z : Nat) := f z=z ∧ c z=0

def toll (F : Nat → Nat → Nat) (M : Nat → Nat → Int) (x : Nat) : Pool :=
  fun i => ¬quietAt (F i) (M i) x

def bandHit (Q : Quad) (z : Nat) := Q.a≤z ∧ z≤Q.b+Q.w

def crown (A B : Pool) (z : Nat) := ∃ x y, A x ∧ B y ∧ z=x+y

end Chomp.Sparse
