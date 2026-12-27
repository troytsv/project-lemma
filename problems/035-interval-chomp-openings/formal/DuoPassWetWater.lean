import DuoPassWetLaw
import ZeroPassClose2
import ZeroPassLift
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers



open FifthHigh Narrow

namespace High
variable {h g : Nat}


structure Bank (a c k m g h t:Nat) (P:Board) : Prop where
  f : Room a c (3*a) P
  l : 5≤g
  u : g+3≤h
  w : h≤m-2
  t0 : 3≤t
  t1 : t<g
  q : ∀ z,z≤a→(P (3*a+z) ↔ z≠2 ∧ z≠t ∧ z≠g ∧ z≠k+h ∧ z≠k+m)
  cap : ∀ z,P z→4*a<z→z=4*a+1 ∨ (4*a+k+g<z ∧ z<4*a+k+h)
  tip : P (4*a+1)
  ev : ys a k P%2=1
  debt : hs a P%2=1

variable (s:Bounds a c k m) (p:Bank a c k m g h t P)
include s p

theorem Bank.zero : P (3*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  exact (p.q 0 (by omega)).mpr (by omega)

theorem Bank.one : P (3*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  exact (p.q 1 (by omega)).mpr (by omega)

theorem Bank.base : P (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  rw [show 4*a=3*a+a by omega,p.q _ (by omega)];omega

theorem Bank.even (l:3*a+1<x) (u:x<4*a) (px:P x)
    (ev:ys a k (cut a c P x)%2=0) : Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  let R:=duo a c P x (4*a+1)
  have f:Room a c (3*a) R:=kept s.toSize p.f (by omega) (by omega)
  have q₀:R (3*a):=⟨⟨p.zero s,by unfold D;omega⟩,by unfold D;omega⟩
  have q₁:R (3*a+1):=⟨⟨p.one s,by unfold D;omega⟩,by unfold D;omega⟩
  have mid (j) (l:m<j) (u:j≤k) (d:3*a+j≠x):R (3*a+j):=
    ⟨⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have cap (z) (q:R z) (l:4*a<z) : 4*a+k<z ∧ z<5*a:=by
    have :=p.cap _ q.1.1 l;have :=q.2;unfold D at this;omega
  have d:hs a R%2=0:=by
    unfold R duo;rw [FifthHigh.extra (by omega)];unfold hs;rw [←toggle (by omega) (by omega) px c]
    have :=p.debt;unfold hs at this;omega
  refine ⟨px,⟨p.tip,by unfold D;omega⟩,?_⟩
  by_cases e:3*a+m<x ∧ x≤3*a+k
  · refine bareAny (P:=R) s f q₀ ?_ (.inl q₁) d ?_
    · intro z q;apply Nat.le_of_not_gt;intro b
      have :=cap _ q b;exact q.1.2 (by unfold D;omega)
    by_cases z:3*a+k=x
    · exact ⟨k-1,by omega,by omega,mid _ (by omega) (by omega) (by omega)⟩
    exact ⟨k,by omega,by omega,mid _ (by omega) (by omega) z⟩
  refine pureY s f q₀ q₁ (fun _ l u=>mid _ l u (by omega)) d cap ?_
    ⟨2,by omega,by omega,fun q=>((p.q 2 (by omega)).mp q.1.1).1 rfl⟩
  change pop R _ _ %2=0
  rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))]
  exact ev

theorem Bank.odd (l:3*a+1<x) (u:x<4*a) (px:P x)
    (ev:ys a k (cut a c P x)%2=1) : Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  let R:=duo a c P x (4*a)
  have q₀:R (3*a):=⟨⟨p.zero s,by unfold D;omega⟩,by unfold D;omega⟩
  have q₁:R (3*a+1):=⟨⟨p.one s,by unfold D;omega⟩,by unfold D;omega⟩
  have f:Room a c (3*a) R:=kept s.toSize p.f (by omega) (by omega)
  refine ⟨px,⟨p.base s,by unfold D;omega⟩,FifthHigh.Odd.loss s (evenTop s) (closeBoth s).1
    ⟨⟨f,q₀,q₁,⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩,
     fun q=>((p.q 2 (by omega)).mp q.1.1).1 rfl,?_,?_⟩
     ?_⟩
  · intro z q w
    have d:z≠4*a:=fun b=>q.2 (.inl b.symm)
    have :=p.cap _ q.1.1 (by omega);omega
  · unfold hs duo;rw [←toggle (by omega) (by omega) (show cut a c P x (4*a) from
      ⟨p.base s,by unfold D;omega⟩) c,←toggle (by omega) (by omega) px c]
    have :=p.debt;unfold hs at this;omega
  · unfold ys;rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    exact ev
  exact fun q=>((p.q (k+m) (by omega)).mp q.1.1).2.2.2.2 rfl

#print axioms Bank.odd
#print axioms Bank.even
end High
end
end Screen.DuoPass.Film
