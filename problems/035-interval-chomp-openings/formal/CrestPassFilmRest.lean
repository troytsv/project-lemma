import CrestPassFilmH
import DuoPassFilmHop
namespace Screen.DuoPass.Middle
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast Layers
open FifthHigh Narrow.Shore Film
variable {a c k m i j t x y z : Nat} {P : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (h : Deck a c k m P)
include s h

theorem Deck.rest (l:4*a+3≤x) (u:x<5*a) (p:P x) (v:¬Flag a k (cut a c P x))
    (miss : ¬P (4*a+3)) (no : ¬Head a m (cut a c P x))
    (last : ¬cut a c P x (5*a-1))
    (onY : cut a c P x (4*a+k+4) ∨ cut a c P x (4*a+k+5)) :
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

  refine ⟨p,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    leaf (P:=R) s t ?_ (fun p=>v (.inl p.1)) (fun p=>last p.1) ?_ ?_⟩
  · intro z l' u' p;by_cases r:z=3
    · subst z;exact miss p.1.1
    apply no;intro j a b q d
    have g:j≠3:=by intro e;subst j;exact miss q.1
    have :j≤4:=Nat.le_of_not_gt (fun v=>d z (by omega) (by omega) p.1)
    omega
  · rw [keep _ (by omega),keep _ (by omega)]
    exact onY.imp (fun p=>⟨p,by omega⟩) (fun p=>⟨p,by omega⟩)
  rw [popEq (Q:=cut a c P x) (by intro z l v;rw [keep _ v,and_iff_left (by omega)])]
  have e : pop (cut a c P x) (4*a+k+3) (5*a)%2≠0:=fun e=>v (.inr e)
  omega

theorem Deck.tip4 (d:ForkLaw a c k m) (miss:¬P (4*a+3)) (y:P (4*a+k+3) ∨ P (4*a+k+4)) :
    ¬goodAt a c off P (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases v:Aperture a k P
  · exact h.tip s d v
  have yes:=y.resolve_left (fun e=>v (.inl e))
  have e : late a k P%2≠1:=fun e=>v (.inr e)
  have w:left a 4 P=1:=by
    refine popSingle (by omega) (by omega) h.head ?_
    intro z l u p;by_cases b:z=4*a+2
    · subst z;exact False.elim (h.miss p)
    by_cases b:z=4*a+3
    · subst z;exact False.elim (miss p)
    omega
  unfold late at e
  rw [Rim.popAdd _ (j:=4*a+k+4+1) (by omega) (by omega),
    popSingle (by omega) (by omega) yes (by intros;omega)] at e
  have g : tail a k 4 P%2=1:=by
    unfold tail;rw [grow _ (by omega),bit0 h.no];omega
  exact ((h.join s d (i:=4) (by omega) (by omega) (by omega) g).flip (by unfold D;omega)).reject

#print axioms Deck.tip4
#print axioms Deck.rest

end Screen.DuoPass.Middle
