module

public import Lemma034.TintStripe

@[expose] public section

namespace Chomp.Sparse
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
def singular (n : Nat) (P : Pool) :=
  ∀ i j, i<n → j<n → P i → P j → i=j

theorem oneCost {P : Pool} (t : singular n P) : num n P≤1 := by
  by_cases b : ∃ i, i<n ∧ P i
  · obtain ⟨i,u,g⟩ := b
    exact Nat.le_of_eq (single u g (fun j l v => t j i l u v g))
  have z : num n P=0 := Classical.byContradiction fun q => b (Fan.nonempty q)
  omega

def keyAt (F : Nat → Nat → Nat) (M : Nat → Nat → Int) (x y : Nat) : Pool :=
  fun i => ¬(F i x+F i y=x+y ∧ M i x+M i y=0)

def formed (A B : Pool) (n : Nat) (F : Nat → Nat → Nat) (M : Nat → Nat → Int)
    (z : Nat) :=
  (∃ x y, A x ∧ A y ∧ z=x+y) ∨
    ∃ a x y, A a ∧ A x ∧ B y ∧ z+a=x+y ∧ singular n (keyAt F M x y)

def adjacent (A : Pool) (w : Nat) (f : Nat → Nat) :=
  ∀ x y a b, A x → A y → A a → A b → x+y<a+b+w → a+b<x+y+w →
    f x+f y+(a+b)=f a+f b+(x+y)

end Chomp.Sparse
