import CrestPassMidDeck
import CrestPassHigh
import CrossShore
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh Narrow.Shore
variable (s : Bounds a c k m) (h : Deck a c k m P)
include s h

theorem Deck.oneBase : Narrow.Shore.Lower a c (cut a c P (4*a+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨⟨h.f.toReady.keep s.toSize (by omega),fun z l u=>
    ⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩⟩,fun z l u=>
    ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  intro z q;have :=h.cap _ q.1;have g:=q.2;unfold D at g;omega

theorem Deck.oneParity : pop (cut a c P (4*a+1)) (4*a+2) (5*a+1)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rw [grow _ (by omega),bit0 (show ¬cut a c P (4*a+1) (5*a) from fun p=>h.no p.1),
    Nat.add_zero,Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
    pop0 (by intro z l u q;have g : z=4*a+2:=(by omega);subst z;exact h.miss q.1),Nat.zero_add]
  rw [popEq (Q:=P) (by intro z l u;apply and_iff_left;unfold D;omega)]
  exact h.odd

theorem Deck.idle (l:4*a+3≤x) (u:x<5*a) (p:P x)
    (noX:∀ z,4*a+3≤z → z≤4*a+m → ¬cut a c P x z) : Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let Q:=cut a c P (4*a+1)
  have r: Q x:=⟨p,by unfold D;omega⟩
  refine ⟨p,⟨h.head,by unfold D;omega⟩,?_⟩
  rw [Interval.swapped]
  refine Narrow.Shore.Lower.mirror s ((h.oneBase s).shed s (by omega)) (shells s) ?_ ?_
  · intro z b v q _
    by_cases e:z=2
    · subst z;omega
    exact False.elim (noX (4*a+z) (by omega) (by omega) ⟨q.1.1,q.2⟩)
  have t:=popDrop (Q:=cut a c Q x) (by omega:4*a+2≤x) (by omega : x<5*a+1) r
    (by intro z l u;change Q z ∧ ¬D _ _ _ _ ↔ _;apply and_congr_right;intro _;unfold D;omega)
  change pop (cut a c Q x) _ _%2=0;have v:=h.oneParity s;unfold Q at *;omega

theorem Deck.root (l:4*a+3≤x) (u:x<5*a) (p:P x) (v:Flag a k (cut a c P x)) :
    Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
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
  refine ⟨p,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,oneLoss s.toSize s.e s.l s.w
    (FifthHigh.one s (leaves s)) t ?_⟩
  change Flag a k R
  unfold Flag at *
  rw [keep _ (by omega),and_iff_left (by omega),
    popEq (Q:=cut a c P x) (by intro z l v;rw [keep _ v,and_iff_left (by omega)])]
  exact v

#print axioms Deck.idle
#print axioms Deck.root

end
end Screen.DuoPass.Middle
