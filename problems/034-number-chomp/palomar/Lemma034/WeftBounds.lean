module

public import Lemma034.WeftCheck

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
namespace Hue
variable (v : Hue R U A B J h Q f c)
include v

theorem between (a : rim Q x) (b : i<Q.w) :
    Q.a≤x+i ∧ x+i≤Q.b+Q.w ∧ 24*J<x+i ∧ x+i<26*J := by
  have := v.dims
  have := v.low (x:=Q.a) (.inl rfl)
  have := v.plane.endRow
  rcases a with rfl|rfl <;> omega

theorem thinCuts (t : span3 J z) (r : ¬bandHit Q z) : stripe R J Q z := by
  intro i b
  obtain ⟨_,_,a₁,a₂⟩ := v.between (.inl rfl) b
  obtain ⟨_,_,b₁,b₂⟩ := v.between (.inr rfl) b
  rw [Nat.add_assoc,Nat.add_assoc _ Q.b,v.plane.order t a₁ a₂,v.plane.order t b₁ b₂]
  have := v.dims
  unfold bandHit at r
  omega

theorem few (t : span3 J z) (r : ¬bandHit Q z) (s : noticed A B f c z) (z' : R z) :
    reliable R A (54*J) h Q f z := by
  have b := v.avoid s
  have rev : ∀ i, i=0 ∨ i=Q.w → (link R (Q.a+i) z ↔ link R (Q.b+i) z) :=
    fun _ a => ⟨v.back t s (ac a) (bc a) (v.turn _ a),v.back t s (bc a) (ac a) (v.switch a)⟩
  refine ⟨rev,?_⟩
  intro g
  refine ⟨b,?_,fun _ a e => v.outside t s a e g,?_,v.thinCuts t r,rev⟩
  · intro l
    have := v.plane.endRow
    have j := v.plane.below z z' (by omega)
    unfold span3 at t
    apply v.diagonal
    · rcases j with l|l|l
      · omega
      · exact l
      have := v.plane.band _ l
      omega
    exact fun p => b (.inl p)
  · intro i a y y' _
    refine ⟨v.shift t s (ac a) (bc a) (v.turn i a) y',?_⟩
    intro u
    have r := v.shift t s (bc a) (ac a) (v.switch a) (v.inv _ y').1 u
    rwa [(v.inv _ y').2] at r

end Hue

namespace Hue
variable (v : Hue R U A B J h Q f c)
include v

theorem large (s : elsewhere A B J z) (r : ¬bandHit Q (z-54*J)) (t : stripe R J Q z) :
    Fits R (54*J) h Q f z := by
  have := s.1
  have := v.plane.endRow
  have := v.dims
  refine ⟨fun a => by have := v.low a;omega,fun e => by omega,?_,?_,t,?_⟩
  · intro i a _
    exact v.plane.empty s (v.first a) (v.ok v.holeExt)
  · intro i a y b _
    exact iff_of_false (v.plane.empty s (v.first (ac a)) (v.ok b))
      (v.plane.empty s (v.first (bc a)) (v.ok (v.inv _ b).1))
  intro i a
  rw [v.plane.reverse s (v.first (ac a)),v.plane.reverse s (v.first (bc a))]
  unfold bandHit at r
  rcases a with rfl|rfl <;> omega

end Hue

theorem Hue.identify (v : Hue R U A B J h Q f c) (l : 54*J≤z)
    (r : ¬bandHit Q (z-54*J)) (a : rim Q x) (b : i<Q.w)
    (e : link R z (54*J+x+i)) :
    ∃ y, A y ∧ z+y=54*J+x+i := by
  obtain ⟨p,t,w⟩ := e
  have m := v.between a b
  have := v.plane.pos
  rcases v.plane.below _ t (by omega) with u|u|u
  · exact False.elim (r (by unfold bandHit;omega))
  · exact ⟨_,u,w.symm⟩
  have := v.plane.band _ u
  omega

theorem Hue.none (v : Hue R U A B J h Q f c) (l : 54*J≤z)
    (r : ¬bandHit Q (z-54*J)) (e : ∀ a b, ¬witness A J z Q a b) :
    stripe R J Q z := by
  have w (x i : Nat) (a : rim Q x) (b : i<Q.w) : ¬link R z (54*J+x+i) := by
    intro h
    obtain ⟨y,t,d⟩ := v.identify l r a b h
    exact e x y ⟨t,a,i,b,d⟩
  exact fun i b => iff_of_false (w _ _ (.inl rfl) b) (w _ _ (.inr rfl) b)
end Chomp.Repeat
