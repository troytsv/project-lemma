import DuoPassNestUpper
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

namespace Nest

namespace Wave
variable (s:Bounds a c k m) (h:Wave a c k m i P)
include s h


theorem tail (p:P x) (l:4*a+k+3≤x) (e:pop P (4*a+k+3) (5*a)%2=0)
    (hit:x=4*a+k+3 ∨ ¬P (4*a+k+3)) :
    ∃ y, cut a c P x y ∧ Wave a c k m i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  have u:=h.cap _ p
  obtain ⟨y,v,w,q,d⟩:=popOther l u p e
  let R:=duo a c P x y
  have up:=(Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q (by omega) c).2.2
  have f:Room a c (4*a) R:=
    ⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨y,⟨q,by unfold D;omega⟩,f,fun z=>h.a0 z.1.1,h.il,h.iu,h.ie,
    fun j l u=>⟨⟨h.head j l u,by unfold D;omega⟩,by unfold D;omega⟩,fun z=>h.miss z.1.1,
    .inr ⟨?_,?_⟩,fun _ z=>h.cap _ z.1.1,?_⟩
  · intro z;rcases hit with rfl|no
    · exact z.1.2 (.inl rfl)
    exact no z.1.1
  · have :=up (4*a+k+3) (5*a) l u v w (by omega);omega
  have :=up (4*a+1) (5*a) (by omega) u (by omega) w (by omega)
  have :=h.parity;omega

theorem turn (p:P x) (l:4*a+3≤x)
    (calm:4*a+k+3≤x → pop P (4*a+k+3) (5*a)%2=0 → x≠4*a+k+3 ∧ P (4*a+k+3)) :
    Answer a c P x (4*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  have u:=h.cap _ p
  let R:=duo a c P x (4*a+2)
  refine ⟨p,⟨h.head _ (by omega) (by omega),by unfold D;omega⟩,
    oneLoss s.toSize s.e s.l s.w (FifthHigh.one s (leaves s)) (h.desk s p l) ?_⟩
  by_cases q:P (4*a+k+3) ∧ x≠4*a+k+3
  · exact .inl ⟨⟨q.1,by unfold D;omega⟩,by unfold D;omega⟩
  right
  by_cases t:4*a+k+3≤x
  · have o:pop P (4*a+k+3) (5*a)%2≠0:=fun e=>q (calm t e).symm
    have :=popDrop (Q:=R) t u p (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro p;unfold Gone D;omega)
    change pop R _ _%2=0;omega
  have ev:=h.fill.resolve_left (fun b=>q ⟨b _ (by omega) (by omega),by omega⟩)
  rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact ev.2
end Wave
#print axioms Wave.tail
#print axioms Wave.turn
end Nest
end
end Screen.DuoPass.Film
