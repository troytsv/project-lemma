import DuoPassFilmHome
import CoastPassIslandFinal
import CrestPassDawnArch
import ZeroPassPaired
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow


structure Shade (a c k : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  full : ∀ j,j≤k → P (3*a+j)
  cap : ∀ z,P z → z<4*a ∨ 4*a+2≤z ∧ z<5*a
  even : hs a P%2=0

namespace Shade

variable (s:Bounds a c k m) (h:Shade a c k P)
include s h

theorem low (l:x≤3*a) : ¬goodAt a c off P x :=
  allLow s h.f (h.full 0 (by omega)) (h.full _ (by have :=s.w;have :=s.l;omega))
    (h.full (k-1) (by omega)) x l

theorem pair (e:pop P (4*a+k+3) (5*a)%2=0) : Answer a c P (3*a+1) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let T:=duo a c P (3*a+1) (3*a+2)
  have low (i) (u:i≤k) (j:i≠1) (b:i≠2) : T (3*a+i):=
    ⟨⟨h.full _ u,by unfold D;omega⟩,by unfold D;omega⟩
  have q: FifthHigh.Shelf a c k m T:=by
    refine ⟨kept s.toSize h.f (by omega) (by omega),low 0 (by omega) (by omega) (by omega),
      fun p=>p.1.2 (.inl rfl),fun p=>p.2 (.inl rfl), fun _ l u=>low _ u (by omega) (by omega),?_,
      Narrow.two (by omega) (by omega) (by omega) (by omega)
        (h.full _ (by omega)) (h.full _ (by omega)) (by omega) h.even c,?_⟩
    · intro z p l;have :=h.cap _ p.1.1;have :=p.2;unfold D at this;omega
    unfold ys
    rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega),
      pop0 (by intro z l u p;exact p.2 (by unfold D;omega)),Nat.zero_add,
      popEq (Q:=P) (by intro z l u;unfold T;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact e
  refine ⟨h.full _ (by omega),⟨h.full _ (by omega),by unfold D;omega⟩,?_⟩
  by_cases t:T (3*a+(k+m))
  · exact Dawn.arch s q ⟨fun _ l u=>low _ (by omega) (by omega) (by omega),t⟩
  refine FifthHigh.paired s q.f q.zero q.first q.mid (fun _ p l=>q.cap _ p (by omega)) q.low q.high
    (iff_of_false (fun p=>by have :=h.cap _ p.1.1;omega) t) ?_
  exact fun p=>t (Islands.down s q.f p (by omega) (by unfold D;omega))

theorem right (l:3≤j) (u:j<a) (p:P (3*a+j))
    (e : pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)%2=0) :
    Answer a c P (3*a+j) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let T:=duo a c P (3*a+j) (3*a+2)
  have low (i) (u:i≤k) (d:i≠j) (b:i≠2) : T (3*a+i):=
    ⟨⟨h.full _ u,by unfold D;omega⟩,by unfold D;omega⟩
  have f:= kept s.toSize h.f (x:=3*a+j) (y:=3*a+2) (by omega) (by omega)
  have z:=low 0 (by omega) (by omega) (by omega)
  have y:=low 1 (by omega) (by omega) (by omega)
  have g:=Narrow.two (by omega) (by omega) (by omega : 3*a<3*a+2) (by omega)
    p (h.full _ (by omega)) (by omega) h.even c
  refine ⟨p,⟨h.full _ (by omega),by unfold D;omega⟩,?_⟩
  have cap (x) (r:T x) (l:4*a<x) : 4*a+k<x ∧ x<5*a := by
    have :=h.cap x r.1.1;have :=r.2;unfold D at this;omega
  by_cases mid:m<j ∧ j≤k
  · refine Narrow.bare s f z ?_ (.inl y) g ?_
    · intro x q;apply Nat.le_of_not_gt;intro b
      have :=cap _ q b;exact q.1.2 (by unfold D;omega)
    apply maxTwo (i:=j) (j:=j)
    intro i l u v;by_cases e:i=j
    · exact .inl e
    exact False.elim (v (low _ (by omega) e (by omega)))
  refine yLift s.toSize s.e s.l s.w f z y (fun _ l u=>low _ u (by omega) (by omega)) g cap ?_
    ⟨2,by omega,by omega,fun p=>p.2 (.inl rfl)⟩
  rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega),
    pop0 (by intro x l u p;exact p.2 (by unfold D;omega)),Nat.zero_add,
    popEq (Q:=cut a c P (3*a+j)) (by intro x l u;exact and_iff_left (by unfold D;omega))]
  exact e
end Shade
#print axioms Shade.pair
#print axioms Shade.right
end
end Screen.DuoPass.Film
