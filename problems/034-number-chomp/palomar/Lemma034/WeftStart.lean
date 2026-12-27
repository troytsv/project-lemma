module

public import Lemma034.SealJoin

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
structure Hue (R U A B : Pool) (J h : Nat) (Q : Quad)
    (f : Nat → Nat) (c : Nat → Int) : Prop where
  plane : Range R A B J h
  dims : 0<Q.w ∧ Q.a+Q.w<Q.b ∧ Q.b+Q.w≤h
  corners : ∀ i, corner Q i → A i ∧ U i
  hole : B Q.k ∧ ¬R Q.k
  diagonal : ∀ x, A x → x≠Q.a → link R x (Q.a+Q.k)
  inv : ∀ y, ext R J Q y → ext R J Q (f y) ∧ f (f y)=y
  label : ∀ y, A y → A (f y)
  zero : f 0=0 ∧ c 0=0
  turn : ∀ i, i=0 ∨ i=Q.w → f (Q.a+i)=Q.b+i
  color : c Q.a=4 ∧ c (Q.a+Q.w)=4 ∧ c Q.b=6 ∧ c (Q.b+Q.w)=6 ∧ c Q.k= -24
  light : ∀ i, A i → -7≤c i
  shade : ∀ i, small A B i → -27≤c i ∧ (c i≤ -20 ∨ -16≤c i)
  trace : ∀ i, small A B i → c i= -20 → ∃ x, A x ∧ x+i=Q.a+Q.k
  linear : ∀ i j x y, A i → small A B j → small A B x → small A B y →
    i+j=x+y → (f i+f j=f x+f y ∧ c i+c j=c x+c y)

structure Family (R U A B : Pool) (J h n : Nat) (D : Nat → Quad)
    (F : Nat → Nat → Nat) (M : Nat → Nat → Int) : Prop where
  plane : Range R A B J h
  atRow : ∀ i, i<n → Hue R U A B J h (D i) (F i) (M i)
  paid : ∀ i, A i → num n (toll F M i)≤1
  paid2 : ∀ i, B i → num n (toll F M i)≤2
  spaced : ∀ i j, i<j → j<n → (D i).b+(D i).w<(D j).a
  close : ∀ i j, i<n → j<n → ∀ x y a b r s,
    A x → A y → A a → A b → r<(D i).w → s<(D j).w →
    x+y+r=a+b+s → F i x+F i y+r=F i a+F i b+s

def clear (A : Pool) (w z : Nat) := ∀ x, A x → z≠x+w

def reliable (R A : Pool) (d h : Nat) (Q : Quad) (f : Nat → Nat) (z : Nat) :=
  (∀ j, j=0 ∨ j=Q.w → (link R (Q.a+j) z ↔ link R (Q.b+j) z)) ∧
    (clear A Q.w z → Fits R d h Q f z)

theorem stable (g : Fits R d h Q f z) : reliable R A d h Q f z :=
  ⟨g.incidence,fun _ => g⟩

namespace Hue
variable (v : Hue R U A B J h Q f c)
include v

theorem first (a : corner Q x) : A x := (v.corners _ a).1

theorem low (a : corner Q x) : 24*J<x ∧ x<26*J :=
  (v.plane.label x (v.first a)).2

theorem line (a : corner Q x) : 4≤c x ∧ c x≤6 ∧ (c x=4 → x=Q.a ∨ x=Q.a+Q.w) := by
  obtain ⟨aa,aw,b,bw,_⟩ := v.color
  rcases a with rfl|rfl|rfl|rfl <;> omega

theorem ok (a : ext R J Q x) : small A B x :=
  a.2.elim (fun t => v.plane.below x t a.1) (fun t => .inr (.inr (t.symm ▸ v.hole.1)))

theorem are (a : corner Q x) : small A B x := .inr (.inl (v.first a))

theorem cell (a : corner Q x) : ext R J Q x := v.plane.point (v.first a)

theorem holeExt : ext R J Q Q.k :=
  ⟨by have := v.plane.band _ v.hole.1;omega,.inr rfl⟩

theorem switch (e : i=0 ∨ i=Q.w) : f (Q.b+i)=Q.a+i := by
  have t := (v.inv _ (v.cell (ac e))).2
  rwa [v.turn i e] at t

theorem moved (a : corner Q x) : f x≠x := by
  have := v.dims
  rcases a with rfl|rfl|rfl|rfl
  · have : f Q.a=Q.b := v.turn 0 (.inl rfl);omega
  · have := v.turn _ (.inr rfl);omega
  · have : f Q.b=Q.a := v.switch (i:=0) (.inl rfl);omega
  have := v.switch (.inr rfl);omega

end Hue
end Chomp.Repeat
