import DuoPassShadeLow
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

namespace Shade
variable (s:Bounds a c k m) (h:Shade a c k P)
include s h


theorem above (p : P x) (l:4*a<x) : Shade a c k (cut a c P x) := by
  have :=s.sum;have :=s.offset
  refine ⟨⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩,
    fun _ u=>⟨h.full _ u,by unfold D;omega⟩,fun _ q=>h.cap _ q.1,?_⟩
  have :=h.cap _ p
  unfold hs
  rw [popEq (Q:=CrestPass.hole a P) (by intro z l u;unfold CrestPass.hole cut;rw [and_iff_left (by unfold D;omega : ¬D a c x (3*a+z))])]
  exact h.even

omit h in
theorem pick (P:Board)
    (o:pop P (4*a+2) (5*a)%2=1) :
    ∃ y,4*a+2≤y ∧ y<5*a ∧ P y ∧
      pop (cut a c P y) (4*a+2) (4*a+k+3)%2=0 ∧
      pop (cut a c P y) (4*a+k+3) (5*a)%2=0 ∧
      ∀ j,3≤j → j≤m → D a c (3*a+j) y ∨
        pop (cut a c P y) (4*a+2) (4*a+j)%2=0 ∨
        pop (cut a c P y) (4*a+k+j+1) (5*a)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega)] at o
  by_cases left : pop P (4*a+2) (4*a+k+3)%2=0
  · obtain ⟨x,l,u,p,low⟩:=popMin (show pop P (4*a+k+3) (5*a)≠0 by omega)
    have d :=popDrop (Q:=cut a c P x) l u p (by
      intro z b g;exact and_congr_right fun _=>by unfold D;omega)
    refine ⟨x,by omega,by omega,p,?_,by omega,?_⟩
    · rw [popEq (Q:=P) (by intro z b g;exact and_iff_left (by unfold D;omega))]
      exact left
    intro j l' u'
    by_cases v : D a c (3*a+j) x
    · exact .inl v
    right;right
    unfold D at v
    rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (l:=4*a+k+3) (by intro z b g t;exact low _ b (by omega) t.1)] at d
    omega
  obtain ⟨x,l,u,p,high⟩:=Narrow.Shore.topPoint (show pop P (4*a+2) (4*a+k+3)≠0 by omega)
  have d :=popDrop (Q:=cut a c P x) l u p (by
    intro z b g;exact and_congr_right fun _=>by unfold D;omega)
  refine ⟨x,l,by omega,p,by omega,?_,?_⟩
  · rw [popEq (Q:=P) (by intro z b g;exact and_iff_left (by unfold D;omega))];omega
  intro j l' u'
  by_cases v : D a c (3*a+j) x
  · exact .inl v
  right;left
  unfold D at v
  rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
    pop0 (l:=4*a+j) (by intro z b g t;exact high _ (by omega) g t.1)] at d
  omega

def Quiet (a c m : Nat) (P : Board) := ∀ j,3≤j → j≤m → ¬goodAt a c off P (3*a+j)

theorem select (o:pop P (4*a+2) (5*a)%2=1) (r:Loss a c off P) :
    ∃ y,4*a+2≤y ∧ y<5*a ∧ P y ∧
      pop (cut a c P y) (4*a+2) (4*a+k+3)%2=0 ∧
      pop (cut a c P y) (4*a+k+3) (5*a)%2=0 ∧ Quiet a c m (cut a c P y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨y,l,u,p,e,f,w⟩:=pick s P o
  refine ⟨y,l,u,p,e,f,?_⟩
  intro j lo hi
  have g:=h.above s p (by omega)
  rcases w j lo hi with b|b|b
  · rintro ⟨q,d⟩
    have eq : cut a c (cut a c P y) (3*a+j)=cut a c P (3*a+j) := by
      funext z;apply propext
      exact ⟨fun p=>⟨p.1.1,p.2⟩,fun p=>⟨⟨p.1,fun v=>p.2 (by unfold D at *;omega)⟩,p.2⟩⟩
    rw [eq] at d
    exact (Interval.recursion.mp r).2 ⟨_,q.1,d⟩
  · exact (g.left s (by omega) hi b).reject
  exact g.tail s lo hi b
end Shade
#print axioms Shade.select
end
end Screen.DuoPass.Film
