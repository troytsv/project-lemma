import FanFifthAEdge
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
theorem front (s : Bounds a c k m) (h:Deck a c k m P)
    (awake : ¬goodAt a c off P (4*a-1))
    (tip : ¬goodAt a c off P (5*a+1))
    (reply : ∀ x,4*a+3≤x → x<5*a → P x → ¬Flag a k (cut a c P x) → ¬goodAt a c off P x) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  by_cases b:x<4*a-m
  · exact h.small s (forkLaw s) x b ⟨p,r⟩
  by_cases b:x<4*a-1
  · exact h.highAll s (by omega) b ⟨p,r⟩
  by_cases b:x=4*a-1
  · subst x;exact awake ⟨p,r⟩
  by_cases b:x=4*a
  · subst x;exact h.origin s ⟨p,r⟩
  by_cases b:x=4*a+1
  · subst x;exact (h.oneBase s).oddOut s (h.oneParity s) r
  by_cases b:x=5*a+1
  · subst x;exact tip ⟨p,r⟩
  have cap:=h.cap _ p
  have g:x≠4*a+2:=by intro b;subst x;exact h.miss p
  have j:x≠5*a:=by intro b;subst x;exact h.no p
  by_cases y:Flag a k (cut a c P x)
  · exact (h.root s (by omega) (by omega) p y).reject ⟨p,r⟩
  exact reply x (by omega) (by omega) p y ⟨p,r⟩

structure Inside (a c k m j : Nat) (P : Board) : Prop extends Deck a c k m P where
  l : 4≤j
  u : j<m
  gone : ¬P (4*a+3)
  ys : ∀ z,4*a+k+2≤z → z<5*a →
    (P z ↔ z≠4*a+k+3 ∧ z<5*a-1 ∧ z≠4*a+k+j)

variable (s : Bounds a c k m) (h : Inside a c k m j P)
include s h
theorem Inside.opened : Aperture a k P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=h.l;have :=h.u
  right;unfold Middle.late
  have :=Bay.twoHoles (P:=P) (by omega : 4*a+k+4≤4*a+k+j)
    (by omega : 4*a+k+j<5*a-1) (by omega : 5*a-1<5*a) (by intro z l u;rw [h.ys _ (by omega) u];omega)
  omega

theorem Inside.oddDay (d:Corner a c k m) (l:4*a+3≤x) (u:x<5*a) (p:P x)
    (b:¬Flag a k (cut a c P x)) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.l;have :=h.u
  obtain ⟨v,_,_⟩:=Deck.flagOff s l u p (h.opened s) b
  by_cases first : cut a c P x (4*a+4)
  · apply Answer.reject
    apply h.mirror s l u p
    intro z l u q head
    have f:z≤4:=Nat.le_of_not_gt fun v=>head _ (by omega) v first
    by_cases z2:z=2
    · subst z;exact False.elim (h.miss q.1)
    by_cases z3:z=3
    · subst z;exact False.elim (h.gone q.1)
    omega
  let R:=duo a c P x (4*a)
  have keep(z) (g:z<5*a):R z ↔ cut a c P x z ∧ z≠4*a:=by
    unfold R duo;apply and_congr_right;intro _;unfold D;omega
  have f : Room a c (4*a) R := by
    refine ⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),?_⟩
    intro z l u;exact ⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have t:Desk a c 1 R:=by
    refine ⟨f,?_,?_,?_⟩
    · intro z q;have :=h.cap _ q.1.1;have b:=q.2;unfold D at b;omega
    · intro i v;rw [keep _ (by omega)]
      by_cases e:i=1
      · subst i;exact iff_of_true ⟨⟨h.head,by unfold D;omega⟩,by omega⟩ rfl
      exact iff_of_false (fun q=>by have :=q.2;obtain rfl : i=2:=(by omega);exact h.miss q.1.1) e
    have t:=popDrop (Q:=R) l u p (by
      intro z l u;rw [keep _ u,and_iff_left (by omega)]
      apply and_congr_right;intro _;unfold D;omega)
    have :=h.odd;omega
  refine Answer.reject (y:=4*a) ⟨p,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    Slab.loss (P:=R) (j:=j) s ⟨t,h.l,h.u,?_,?_⟩ d⟩
  · intro z l u p
    by_cases w:z=4*a+2
    · subst z;exact h.miss p.1.1
    by_cases w:z=4*a+3
    · subst z;exact h.gone p.1.1
    rw [show z=4*a+4 by omega] at p;exact first p.1
  intro z l u
  rw [keep _ u,cut,h.ys _ (by omega) u]
  unfold D;omega

theorem Inside.loss (d:Corner a c k m) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=h.l;have :=h.u;have :=s.e
  apply front s h.toDeck _ (h.tip s (forkLaw s) (h.opened s)) (fun _=>h.oddDay s d)
  apply Answer.reject
  apply h.highH s
  have :=Bay.twoHoles (P:=P) (by omega : 4*a+k+2≤4*a+k+3)
    (by omega : 4*a+k+3<4*a+k+j) (by omega : 4*a+k+j<5*a-1)
    (by intro z l u;rw [h.ys _ (by omega) (by omega)];omega)
  omega
#print axioms Inside.loss
end Window
end Ends
end
end Screen.DuoPass.FanFifth
