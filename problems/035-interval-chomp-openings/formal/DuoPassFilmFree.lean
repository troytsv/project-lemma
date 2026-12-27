import DuoPassFilmHop
import DuoPassFilmLeft
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


def Free (a k i t z : Nat) := 4*a+i<z ∧ z<4*a+t ∨ 4*a+k+(t+1)<z ∧ z<5*a

namespace Field
variable (s : Bounds a c k m) (h : Field a c k m i t P)
include s h

theorem mate (p : P x) (g : Free a k i t x) :
    ∃ y,P y ∧ x≠y ∧ Free a k i t y := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.odd
  have :=h.hi;have :=h.it;have :=h.lo;have :=h.il;have :=h.ie
  let Q := fun z=>P z ∧ Free a k i t z
  have e : pop Q (4*a+1) (5*a)%2=0 := by
    have f:=h.parity
    rw [Rim.popAdd _ (j:=4*a+t) (by omega) (by omega),
        Rim.popAdd P (j:=4*a+i+1) (r:=4*a+t) (by omega) (by omega),
        grow _ (by omega),bit0 h.miss,popfull (by intro z l u;exact h.head z (by omega) u),
        Rim.popAdd _ (j:=4*a+k+(t+1)+1) (l:=4*a+t) (by omega) (by omega),
        grow _ (by omega),bit0 h.stop,
        popfull (l:=4*a+t) (by intro z l u;exact h.belt z (by omega) (by omega))] at f
    rw [Rim.popAdd _ (j:=4*a+t) (by omega) (by omega),
        Rim.popAdd Q (j:=4*a+i+1) (r:=4*a+t) (by omega) (by omega),
        pop0 (l:=4*a+1) (by intros;unfold Q Free;omega),
        popEq (l:=4*a+i+1) (P:=Q) (Q:=P) (by intro z l u;unfold Q;apply and_iff_left;unfold Free;omega),
        Rim.popAdd _ (j:=4*a+k+(t+1)+1) (l:=4*a+t) (by omega) (by omega),
        pop0 (l:=4*a+t) (by intros;unfold Q Free;omega),
        popEq (P:=Q) (Q:=P) (by intro z l u;unfold Q;apply and_iff_left;unfold Free;omega)]
    omega
  obtain ⟨y,_,_,q,d⟩:=popOther (x:=x) (by unfold Free at g;omega) (by unfold Free at g;omega) ⟨p,g⟩ e
  exact ⟨_,q.1,Ne.symm d,q.2⟩

theorem next (il:2≤j) (ji:j≤i) (e:j%2=0)
    (p:P x) (q:P y) (d:x≠y)
    (g:j=i ∧ Free a k i t x ∧ Free a k i t y ∨
      j<i ∧ (x=4*a+j ∧ y=x+1 ∨ y=4*a+j ∧ x=y+1)) :
    Field a c k m j t (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have :=h.hi;have :=h.it;have :=h.lo;have :=h.il;have :=h.ie;have :=h.iu
  unfold Free at g
  have kpt (z) (r:P z) (u:z≤5*a+1 ∧ z<4*a+j ∨ 4*a+t≤z ∧ z≤4*a+k+t ∨
      z=5*a ∨ z=5*a+1 ∨ z=5*a+k+t) : duo a c P x y z :=
    ⟨⟨r,by unfold D;omega⟩,by unfold D;omega⟩
  have top (z) (r:duo a c P x y z) : z<5*a+j ∨ z=5*a+k+t := by
    have :=h.top z r.1.1;have :=r.1.2;have :=r.2;unfold D at *;omega
  refine ⟨⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>kpt _ (h.f.haveAt _ l u) (by omega)⟩,il,by omega,e,
      fun _ l u=>kpt _ (h.head _ l (by omega)) (by omega),?_,kpt _ h.mid (by omega),
      fun _ l u=>kpt _ (h.fills _ l (by omega)) (by omega),
      kpt _ h.b (by omega),?_,fun _ r=>by have :=top _ r;omega⟩,
      h.lo,by omega,h.hi,?_,fun z l u=>kpt _ (h.belt _ l u) (by omega),
      fun r=>h.stop r.1.1,kpt _ h.b0 (by omega),kpt _ h.anchor (by omega),top,?_⟩
  · by_cases b:j=i
    · subst j;exact fun r=>h.miss r.1.1
    rw [duo_eq];unfold Gone D;omega
  · intro z l u b;rw [duo_eq,duo_eq,h.twins z l (by omega) b]
    exact and_congr_right fun _=>by unfold Gone D;omega
  · intro b
    by_cases v:j=i
    · subst j;exact fun r=>h.extra (by omega) r.1.1
    rw [duo_eq];unfold Gone D;omega
  have g:=(Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q d c).2.2
    (4*a+1) (5*a) (by omega) (by omega) (by omega) (by omega) (by omega)
  have :=h.parity;omega

end Field
#print axioms Field.next
end
end Screen.DuoPass.Film
