module

public import Lemma034.TintBounds

@[expose] public section

namespace Chomp.Sparse
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
def elsewhere (A B : Pool) (J z : Nat) := 54*J≤z ∧ ¬crown A B z

theorem Range.empty (u : Range R A B J h) (s : elsewhere A B J z)
    (a : A x) (b : small A B y) : ¬link R z (x+y) := by
  rintro ⟨i,p,e⟩
  have := s.1
  have := (u.label x a).2
  rcases b with t|t|t
  · omega
  · have := (u.label y t).2;omega
  have := u.band _ t
  have := u.classify (u.below i p (by omega))
  exact s.2 ⟨x,y,a,t,by omega⟩

theorem Range.reverse (u : Range R A B J h) (s : elsewhere A B J z)
    (a : A x) : link R x z ↔ 54*J+x≤z := by
  have := (u.label x a).2
  have := s.1
  constructor
  · rintro ⟨i,p,e⟩
    by_cases b : 54*J≤i
    · omega
    rcases u.below _ p (by omega) with t|t|t
    · omega
    · have := (u.label _ t).2;omega
    exact False.elim (s.2 ⟨_,_,a,t,e⟩)
  intro g
  exact ⟨_,u.full (z-x) (by omega),by omega⟩

end Chomp.Sparse
