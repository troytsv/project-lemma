module

public import Lemma034.TintDense

@[expose] public section

namespace Chomp.Sparse
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
def witness (A : Pool) (J z : Nat) (Q : Quad) (a b : Nat) :=
  A b ∧ rim Q a ∧ ∃ r, r<Q.w ∧ z+b=54*J+a+r

end Chomp.Sparse
