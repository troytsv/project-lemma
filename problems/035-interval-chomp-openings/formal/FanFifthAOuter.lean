import FanFifthAGuard
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Window
structure Outer (a c k m x : Nat) (P : Board) : Prop extends Deck a c k m P where
  early : Middle.left a (m-2) P%2=1
  highRow : ∀ z,4*a+m≤z → z<5*a → (P z ↔ z<5*a-1 ∧ z≠x)

variable (s : Bounds a c k m) (h : Outer a c k m x P)
include s h

theorem Outer.tip : ¬goodAt a c off P (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases b : P (4*a+k+3)
  · exact h.toDeck.tip s (forkLaw s) (.inl b)
  have g:x=4*a+k+3:=by
    apply Classical.byContradiction;intro e
    exact b ((h.highRow _ (by omega) (by omega)).mpr (by omega))
  have d : Middle.tail a k (m-2) P=1 := by
    unfold Middle.tail
    refine popSingle (by omega) (by omega)
      ((h.highRow (5*a-2) (by omega) (by omega)).mpr (by omega)) ?_
    intro z l u p
    have t:z<5*a := Nat.lt_of_not_ge fun r=>h.no (by rwa [show 5*a=z by omega])
    have :=(h.highRow z (by omega) t).mp p;omega
  exact ((h.join s (forkLaw s) (by omega) (by omega) h.early (by rw [d])).flip (by unfold D;omega)).reject

theorem Outer.holes (l:4*a+3≤y) (u:y<5*a)
    (b:¬Flag a k (cut a c P y)) :
    ∃ j,4≤j ∧ j<m ∧ 4*a+k+3≤x ∧ 4*a+k+3≤y ∧
      (∀ z,4*a+k+2≤z → z<5*a →
        (cut a c P y z ↔ z≠4*a+k+3 ∧ z<5*a-1 ∧ z≠4*a+k+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  have band(z)(l':4*a+k+2≤z)(u':z<5*a) :
      cut a c P y z ↔ z<5*a-1 ∧ z≠x ∧ z≠y := by
    rw [cut,h.highRow _ (by omega) u'];unfold D;omega
  have side : x=4*a+k+3 ∨ y=4*a+k+3 := by
    apply Classical.byContradiction;intro h
    exact b (.inl ((band _ (by omega) (by omega)).mpr (by omega)))
  have d : ∃ z,4*a+k+4≤z ∧ z<5*a-1 ∧ (z=x ∨ z=y) := by
    apply Classical.byContradiction;intro n
    apply b;right
    rw [show 5*a=5*a-1+1 by omega,grow _ (by omega),
      bit0 (show ¬cut a c P y (5*a-1) from fun p=>by have :=(band _ (by omega) (by omega)).mp p;omega),
      Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
      pop0 (by intro z l u p;have :=(band z (by omega) (by omega)).mp p;omega),
      popfull (by intro z l u;exact (band z (by omega) (by omega)).mpr ⟨u,fun e=>n ⟨_,l,u,.inl e⟩,fun e=>n ⟨_,l,u,.inr e⟩⟩)]
    omega
  obtain ⟨z,l,u,w⟩:=d
  refine ⟨z-(4*a+k),by omega,by omega,by omega,by omega,?_⟩
  intro t l u;rw [band _ l u];omega

theorem Outer.loss (d:Corner a c k m) (awake:¬goodAt a c off P (4*a-1)) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply front s h.toDeck awake (h.tip s)
  intro y l u p b
  obtain ⟨j,jl,ju,xv,yv,q⟩:=h.holes s l u b
  obtain ⟨z,zv,pz,e⟩ : ∃ z,(z=4*a+3 ∨ z=4*a+m) ∧ P z ∧ (z=4*a+3 ∨ ¬P (4*a+3)) := by
    by_cases a':P (4*a+3)
    · exact ⟨_,.inl rfl,a',.inl rfl⟩
    exact ⟨_,.inr rfl,(h.highRow _ (by omega) (by omega)).mpr (by omega),.inr a'⟩
  let T:=duo a c P y z
  have cap (t) (p:T t) : t≤5*a+1:=h.cap t p.1.1
  have low (t) (l:t≤4*a+1) (p:P t) : T t := ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  have free:=Middle.budget s (P:=T) (x:=0) (by
    intro t l u _
    exact ⟨⟨(h.highRow t (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
  have de:Deck a c k m T := by
    refine ⟨⟨⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun t l u=>low t (by omega) (h.f.haveAt t l u)⟩,
      fun t p l=>False.elim (by have :=cap t p;omega)⟩, low _ (by omega) h.head,
      fun p=>h.miss p.1.1, ⟨⟨h.point,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      fun p=>h.no p.1.1,cap,?_,by omega⟩
    have :=dropTwo (a:=a) (c:=c) p pz (by omega) l u (by omega) (by omega) (by omega) (by omega)
    have :=h.odd;unfold T;omega
  refine Answer.reject (y:=z) ⟨p,⟨pz,by unfold D;omega⟩,Inside.loss (P:=T) (j:=j) s
    ⟨de,jl,ju,?_,?_⟩ d⟩
  · intro p
    rcases e with rfl|e
    · exact p.2 (.inl rfl)
    exact e p.1.1
  intro t l u
  exact (and_iff_left (by unfold D;omega : ¬D a c z t)).trans (q _ l u)
#print axioms Outer.loss
end Window
end Ends
end
end Screen.DuoPass.FanFifth
