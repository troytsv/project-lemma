module

public import Lemma034.TintMarks

@[expose] public section

namespace Chomp.Sparse
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
def noticed (A B : Pool) (f : Nat → Nat) (c : Nat → Int) (z : Nat) :=
  ∀ i x y, A i → small A B x → small A B y → i+x=z+y →
    f i+f x=z+f y ∧ c i+c x=c y

def span3 (J z : Nat) :=
  (24*J<z ∧ z<26*J) ∨ (49*J<z ∧ z<51*J) ∨ (73*J<z ∧ z<77*J)

end Chomp.Sparse
