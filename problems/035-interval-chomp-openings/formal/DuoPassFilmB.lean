import DuoPassFilmA
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

namespace Base
variable (s : Bounds a c k m) (h : Base a c k m i P)
include s h

theorem lowP (d : GapLaw a c k m) (l:3*a<x) (u:x≤3*a+m) : ¬goodAt a c off P x := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  by_cases v:Middle.left a j P%2=0
  · exact (h.central s (by omega) (by omega) v).reject
  have e:2≤j:=by
    by_cases b:j=1
    · subst j;unfold Middle.left at v;rw [pop0 (by intros;omega)] at v;omega
    omega
  by_cases b:Middle.tail a k j P%2=0
  · exact (Cross.firstReply s h.f e (by omega) b).reject
  exact (h.join s d e (by omega) (by omega) (by omega)).reject

theorem baseB (d : GapLaw a c k m) : ¬goodAt a c off P (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.il;have :=h.iu;have :=h.ie
  by_cases b:Middle.tail a k 2 P%2=1
  · have f:Middle.left a 2 P%2=1:=by
      unfold Middle.left;rw [popfull (by intro z l u;exact h.head _ (by omega) (by omega))];omega
    exact ((h.join s d (by omega) (by omega) f b).flip (by unfold D;omega)).reject
  have o:Middle.left a (i+1) P%2=1:=by
    unfold Middle.left
    rw [←Nat.add_assoc,grow _ (by omega),bit0 h.miss,popfull (by intro z l u;exact h.head z (by omega) u)]
    omega
  have v:Middle.tail a k (i+1) P%2=1:=by
    unfold Middle.tail at b ⊢
    rw [Rim.popAdd _ (j:=4*a+k+(i+1)+1) (by omega) (by omega),
      popfull (by intro z l u;exact h.fills _ (by omega) (by omega))] at b
    omega
  exact ((h.join s d (by omega) (by omega) o v).flip (by unfold D;omega)).reject

theorem below (d : GapLaw a c k m) (l:x<4*a-1) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.iu
  by_cases b:x≤3*a
  · exact CoastPass.initial s.toSize s.e h.f (by omega) b
  by_cases e:x≤3*a+m
  · exact h.lowP s d (by omega) e
  by_cases u:x<4*a-m
  · have g:=CoastPass.center s.toSize s.e h.f (by omega) (j:=x-3*a) (by omega) (by omega)
    rw [show 3*a+(x-3*a)=x by omega] at g
    exact g.reject
  have p : clip (5*a+2) P (4*a+m):=⟨h.mid,by omega⟩
  have f {q : Nat} (y : q=m ∨ q=m+1) (g : Middle.left a q (clip (5*a+2) P)%2=0) :
      ¬goodAt a c off P x := by
    exact (h.lift (h.low.cutRight s (x:=x) (y:=3*a+q) (i:=q) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro z v w;unfold D;omega) g) (by
        intro b v w;have :=h.cap _ v;unfold D;omega)).reject
  by_cases q : Middle.left a m (clip (5*a+2) P)%2=0
  · exact f (.inl rfl) q
  refine f (.inr rfl) ?_
  unfold Middle.left at q ⊢;rw [←Nat.add_assoc,grow _ (by omega),bit1 p];omega

theorem lastH (e : pop P (4*a+k+2) (5*a-1)%2=0) : ¬goodAt a c off P (4*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have y:pop (clip (5*a+2) P) (4*a+k+2) (5*a-1)%2=0:=by
    rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by omega))];exact e
  exact (h.lift (h.low.highH s y) (by intro b p l;unfold D;omega)).reject

end Base
end
end Screen.DuoPass.Film
