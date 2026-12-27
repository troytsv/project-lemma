import CrestPassMidSlant
import GapPassFrontOdd
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh

structure Ridge (a c k m : Nat) (P : Board) : Prop extends Land a c k m P where
  head : P (4*a+1)
  miss : ¬P (4*a+2)
  third : P (4*a+3)
  sum : pop P (4*a+1) (5*a)%2=0
  pre : Fork.xs a m P%2=0

variable (s : Bounds a c k m) (h : Ridge a c k m P)
include s h

omit s in
theorem Ridge.first : pop P (4*a+1) (4*a+3) = 1 := by
  rw [show 4*a+3=4*a+2+1 by omega,grow _ (by omega),bit0 h.miss,
      show 4*a+2=4*a+1+1 by omega,grow _ (by omega),bit1 h.head,pop0 (by intros;omega)]

theorem Ridge.odd : pop P (4*a+3) (5*a)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have t:=h.sum
  rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),h.first] at t
  omega

theorem Ridge.root (l:4*a+3≤x) (u:x<5*a) (p:P x)
    (stop:∀ z,P z → ¬D a c x z → z≤5*a+1) (v:Flag a k (cut a c P x)) :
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
    · intro z q;have :=stop _ q.1.1 q.1.2;have b:=q.2;unfold D at b;omega
    · intro i v;rw [keep _ (by omega)]
      by_cases e:i=1
      · subst i;exact iff_of_true ⟨⟨h.head,by unfold D;omega⟩,by omega⟩ rfl
      exact iff_of_false (fun q=>by have :=q.2;obtain rfl : i=2:=(by omega);exact h.miss q.1.1) e
    have t:=popDrop (Q:=R) l u p (by
      intro z l u;rw [keep _ u,and_iff_left (by omega)]
      apply and_congr_right;intro _;unfold D;omega)
    have :=h.odd s;omega
  refine ⟨p,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,oneLoss s.toSize s.e s.l s.w
    (FifthHigh.one s (leaves s)) t ?_⟩
  change Flag a k R
  unfold Flag at *
  rw [keep _ (by omega),and_iff_left (by omega),
    popEq (Q:=cut a c P x) (by intro z l v;rw [keep _ v,and_iff_left (by omega)])]
  exact v


theorem Ridge.wet (b:P (5*a)) : Answer a c P (4*a+1) (3*a+m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (4*a+1) (3*a+m)
  have q (r) (u:r≤a) : R (3*a+r) ↔ r≠m:=by
    unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))]
    unfold D;omega
  have cap (z) (p:R z) : z≤4*a ∨ (4*a+3≤z ∧ z<4*a+m) ∨ (4*a+k+m<z ∧ z≤5*a):=by
    have :=h.top _ p.1.1;have l:=p.1.2;have t:=p.2;unfold D at t l
    have g:z≠4*a+2:=by intro e;subst z;exact h.miss p.1.1
    omega
  have point:R (5*a):=⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨h.head,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    GapPass.Solo.oddHead (P:=R) (i:=3) s (CrestPass.kept s.toSize h.room (by omega) (by omega))
    (by omega) (by omega) (by omega) (by decide) q cap
    ⟨⟨h.third,by unfold D;omega⟩,by unfold D;omega⟩ point ?_ ?_⟩
  · have e:=h.pre
    unfold Fork.xs at e
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),show 4*a+2=4*a+1+1 by omega,
      grow _ (by omega),bit1 h.head,pop0 (by intros;omega),show 4*a+1+1=4*a+2 by omega] at e
    rw [Rim.popAdd _ (j:=4*a+m) (by omega) (by omega),
      pop0 (l:=4*a+m) (by intro z l u p;have :=cap _ p;omega),
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    omega
  rw [grow _ (by omega),bit1 point,pop0 (by intro z l u p;have :=cap _ p;omega)]

#print axioms Ridge.root
#print axioms Ridge.wet

end
end Screen.DuoPass.Middle
