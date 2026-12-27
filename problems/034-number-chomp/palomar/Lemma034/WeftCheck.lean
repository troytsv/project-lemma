module

public import Lemma034.WeftStart

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
namespace Hue
variable (v : Hue R U A B J h Q f c)
include v

theorem toSparse (e : ext R J Q x) (p : c x≠ -24) : R x :=
  e.2.resolve_right fun q => p (q.symm ▸ v.color.2.2.2.2)

theorem forward (i' : corner Q i) (j' : corner Q j) (s : f i=j)
    (a : ext R J Q x) (u : R (i+x)) : R (j+f x) := by
  by_cases big : 54*J≤i+x
  · have := v.low i'
    have := v.low j'
    have b : B (f x) := by
      rcases v.ok (v.inv _ a).1 with q|q|q
      · have := (v.inv _ a).2
        rw [q,v.zero.1] at this
        omega
      · have t := v.label _ q
        rw [(v.inv _ a).2] at t
        have := (v.plane.label _ t).2;omega
      exact q
    have := v.plane.band _ b
    exact v.plane.full _ (by omega)
  have m : ext R J Q (i+x) := ⟨by omega,.inl u⟩
  have eq := v.linear _ _ _ _ (v.first i') (v.ok a) (v.ok m) (.inl rfl) (by omega)
  rw [s,v.zero.1,Nat.add_zero] at eq
  rw [eq.1]
  apply v.toSparse (v.inv _ m).1
  have e := v.linear _ _ _ _ (v.first j') (v.ok (v.inv _ a).1) (v.ok (v.inv _ m).1)
    (.inl rfl) (by omega)
  have := v.line j'

  have := v.shade _ (v.ok (v.inv _ a).1)
  have := v.zero.2
  omega

theorem regular : Regular R U (54*J) h Q f := by
  refine ⟨v.dims,⟨v.holeExt.1,v.hole.2⟩,?_,v.inv,?_⟩
  · intro i b
    have := v.low b
    have := v.plane.band _ v.hole.1
    exact ⟨(v.corners i b).2,v.plane.full _ (by omega)⟩
  intro i e x b
  refine ⟨v.forward (ac e) (bc e) (v.turn _ e) b,?_⟩
  intro u
  have t := v.forward (bc e) (ac e) (v.switch e) (v.inv _ b).1 u
  rwa [(v.inv _ b).2] at t

theorem fixed (a : small A B z) (e : quietAt f c z) : noticed A B f c z := by
  intro i x y i' t u b
  have q := v.linear i x z y i' t a u b
  simpa only [e.1,e.2,Int.zero_add] using q

theorem fixed2 (a : A x) (b : B y) (e : quietAt f c x) (u : quietAt f c y) :
    noticed A B f c (x+y) := by
  intro i j k t x' y' eq
  have := (v.plane.label i t).2
  have := (v.plane.label x a).2
  have := v.plane.band _ b
  have := v.plane.classify x'
  have := v.plane.classify y'
  have l : k=0 := by omega
  subst k
  have q := v.linear _ _ _ _ t x' (.inr (.inl a)) (.inr (.inr b)) (by omega)
  simpa only [v.zero.1,v.zero.2,e.1,e.2,u.1,u.2,Nat.add_zero,Int.zero_add] using q

theorem shift (t : span3 J z) (s : noticed A B f c z) (a : corner Q i) (b : corner Q j)
    (e : f i=j) (x' : ext R J Q x) (u : link R z (i+x)) : link R z (j+f x) := by
  obtain ⟨y,h',r⟩ := u
  have := v.low a
  have := v.plane.classify (v.ok x')
  unfold span3 at t
  have z0 : ext R J Q y := ⟨by omega,.inl h'⟩
  obtain ⟨g,_⟩ := s _ _ _ (v.first a) (v.ok x') (v.ok z0) r
  rw [e] at g
  refine ⟨_,v.toSparse (v.inv _ z0).1 ?_,g⟩
  have := (s _ _ _ (v.first b) (v.ok (v.inv _ x').1) (v.ok (v.inv _ z0).1) g).2
  have := v.line b
  have := v.shade _ (v.ok (v.inv _ x').1)
  omega

theorem back (t : span3 J z) (s : noticed A B f c z) (a : corner Q i) (b : corner Q j)
    (e : f i=j) (u : link R i z) : link R j z := by
  obtain ⟨y,h',r⟩ := u
  have := v.low a
  unfold span3 at t
  have z0 : ext R J Q y := ⟨by omega,.inl h'⟩
  obtain ⟨g,_⟩ := s _ _ 0 (v.first a) (v.ok z0) (.inl rfl) (by omega)
  rw [e,v.zero.1,Nat.add_zero] at g
  refine ⟨_,v.toSparse (v.inv _ z0).1 ?_,g.symm⟩
  have := (s _ _ 0 (v.first b) (v.ok (v.inv _ z0).1) (.inl rfl) (by omega)).2
  have := v.line b
  have := v.zero.2
  omega

theorem outside (t : span3 J z) (s : noticed A B f c z) (a : corner Q i)
    (e : i≠Q.a) (g : clear A Q.w z) : ¬link R z (i+Q.k) := by
  rintro ⟨j,u,w⟩
  have := v.low a
  have := v.plane.band _ v.hole.1
  unfold span3 at t
  have y := v.plane.below _ u (by omega)
  have := (s _ _ _ (v.first a) (v.ok v.holeExt) y w).2
  have := v.shade _ y
  have := v.color.2.2.2.2
  have := v.line a
  obtain ⟨x,t',r⟩ := v.trace _ y (by omega)
  have := (v.line a).2.2 (by omega)
  exact g _ t' (by omega)

theorem avoid (s : noticed A B f c z) : ¬corner Q z := by
  intro a
  have := (s z 0 0 (v.first a) (.inl rfl) (.inl rfl) rfl).1
  exact v.moved a (Nat.add_right_cancel this)

end Hue
end Chomp.Repeat
