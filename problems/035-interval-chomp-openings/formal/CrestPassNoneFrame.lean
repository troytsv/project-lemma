import CoastPassWedge
import CoastPassPOdd
import CoastPassLastX
import DuoPassYComplete
namespace Screen.Coast
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j x y z b : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
namespace Slack

structure Frame (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (4*a+1) P
  row : ∀ x, 4*a≤x → x<5*a → (P x ↔ x≠4*a+k+3)
  one : P (5*a+1)
  zero : ¬P (5*a)
  cap : ∀ x, P x → x<5*a+m
  ev : pop P (5*a+2) (5*a+m)%2=0

theorem beginAt (s : Bounds a c k m) (p : Prop) :
    Frame a c k m (back a c a (k+3) (fun t=>0<t ∧ band m p p t)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=back a c a (k+3) (fun t=>0<t ∧ band m p p t)
  have high (x) (l:5*a≤x) : R x ↔ 5*a<x ∧ (x<5*a+m-2 ∨ x<5*a+m ∧ p) := by
    unfold R back band
    simp only [Nat.not_lt.mpr l,false_and,false_or,l,true_and]
    by_cases b:p <;> simp [b] <;> omega
  have low (x) (l:x<5*a) : R x ↔ Physical.Board a c x ∧ x≠4*a+k+3 := by
    unfold R back
    simp only [Nat.not_le.mpr l,false_and,or_false,l,true_and,Nat.add_assoc]
    exact and_congr_right fun _=>and_iff_right (by omega)
  have cap (x) (g:R x) : x<5*a+m := by
    by_cases l : x<5*a
    · omega
    have := (high _ (by omega)).mp g;omega
  refine ⟨frontRoom s.region (by omega) ⟨?_,?_,?_⟩,?_,(high _ (by omega)).mpr (by omega),
    fun h=>by have := (high _ (by omega)).mp h;omega,cap,?_⟩
  · intro x h;by_cases l:x<5*a
    · exact ((low _ l).mp h).1
    exact Narrow.prepared s _ (by omega)
  · intro x l b;exact (low _ (by omega)).mpr ⟨b,by omega⟩
  · intro y g x d e
    have v:=cap _ g
    by_cases h : x=y
    · rwa [h]
    unfold D at e
    exact (low _ (by omega)).mpr ⟨d,by omega⟩
  · intro z l u;change R z ↔ _;rw [low z u,and_iff_right (Narrow.prepared s _ (by omega))]
  change pop R _ _%2=0
  by_cases b : p
  · rw [popfull (by intro x l u;exact (high _ (by omega)).mpr ⟨by omega,.inr ⟨by omega,b⟩⟩)];omega
  rw [Rim.popAdd _ (j:=5*a+m-2) (by omega) (by omega),
    pop0 (l:=5*a+m-2) (by intro x l u q;have t:=(high _ (by omega)).mp q;exact b (t.2.resolve_left (by omega)).2),
    popfull (by intro x l u;exact (high _ (by omega)).mpr (by omega))]
  omega

variable (s : Bounds a c k m) (B : Frame a c k m P)
include s B

theorem cyclePair (p:P x) (l:5*a+2≤x) :
    ∃ y, cut a c P x y ∧ Frame a c k m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have u:=B.cap _ p
  obtain ⟨y,g,v,t,h⟩:=popOther l u p B.ev
  let R:=duo a c P x y
  have hold (z) (d:z<5*a+2) : R z ↔ P z := by
    unfold R duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  have b : Room a c (4*a+1) R := by
    refine ⟨(B.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),?_⟩
    intro z l r;exact (hold _ (by omega)).mpr (B.f.haveAt _ l r)
  have q:cut a c P x y:=⟨t,by unfold D;omega⟩
  refine ⟨y,q,b,fun z l r=>(hold _ (by omega)).trans (B.row _ l r),
    (hold _ (by omega)).mpr B.one,fun p=>B.zero p.1.1,fun z r=>B.cap _ r.1.1,?_⟩
  have m₁:=popDrop (Q:=cut a c P x) l u p (by
    intro z g v;unfold cut;apply and_congr_right;intro _;unfold D;omega)
  have m₂:=popDrop (Q:=R) g v q (by
    intro z g v;unfold R duo cut;apply and_congr_right;intro _;unfold D;omega)
  change pop R _ _%2=0;have :=B.ev;omega

#print axioms beginAt
#print axioms cyclePair

end Slack
end
end Screen.Coast
