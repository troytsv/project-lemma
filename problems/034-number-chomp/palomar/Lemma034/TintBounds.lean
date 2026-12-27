module

public import Lemma034.TintSignal

@[expose] public section

namespace Chomp.Sparse
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
def stripe (R : Pool) (J : Nat) (Q : Quad) (z : Nat) :=
  ∀ i, i<Q.w → (link R z (54*J+Q.a+i) ↔ link R z (54*J+Q.b+i))

theorem Range.order (u : Range R A B J h) (t : span3 J z)
    (a : 24*J<x) (b : x<26*J) :
    link R z (54*J+x) ↔ z≤x := by
  constructor
  · rintro ⟨y,c,d⟩
    by_cases k : 54*J≤y
    · omega
    have := u.classify (u.below _ c (by omega))
    unfold span3 at t
    omega
  intro v
  exact ⟨_,u.full (54*J+x-z) (by omega),by omega⟩

end Chomp.Sparse
