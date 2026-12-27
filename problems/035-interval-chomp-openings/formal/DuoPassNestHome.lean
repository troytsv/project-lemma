import DuoPassNestY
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


theorem loss : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction v : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
  have :=h.iu;have :=h.il
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  have :=h.cap _ p
  by_cases b:x≤3*a
  · exact CoastPass.initial s.toSize s.e h.f (by omega) b ⟨p,r⟩
  by_cases b:x<4*a
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases q:j≤m
    · exact h.lowQ s (rule s) (by omega) q ⟨p,r⟩
    exact h.high s (by omega) (by omega) ⟨p,r⟩
  have ee:x≠4*a:=fun t=>h.a0 (t ▸ p)
  by_cases b:x=4*a+1
  · subst x;exact h.left s ⟨p,r⟩
  by_cases b:x=4*a+2
  · subst x
    exact ((h.turn s (h.head (4*a+3) (by omega) (by omega)) (by omega)
      (by intros;omega)).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases d:4*a+k+3≤x ∧ pop P (4*a+k+3) (5*a)%2=0 ∧ (x=4*a+k+3 ∨ ¬P (4*a+k+3))
  · obtain ⟨y,q,w⟩:=h.tail s p d.1 d.2.1 d.2.2
    have dec:=size_down (Q:=duo a c P x y) (fun _ q=>q.1.1) p (fun q=>q.1.2 (.inl rfl))
      (5*a) (by omega)
    exact (Interval.recursion.mp r).2 ⟨y,q,ih _ (v ▸ dec) w rfl⟩
  exact (h.turn s p (by omega) (fun l e=>⟨fun b=>d ⟨l,e,.inl b⟩,
    Classical.byContradiction (fun b=>d ⟨l,e,.inr b⟩)⟩)).reject ⟨p,r⟩
end Wave
theorem homes (s:Bounds a c k m) : HomeLaw a c k m := by
  refine toHome s ?_
  intro P i h
  exact Wave.loss s (i:=i) ⟨h.f,h.a0,h.il,h.iu,h.ie,h.head,h.miss,.inl h.fill,h.cap,h.parity⟩
#print axioms Wave.loss
#print axioms homes
end Nest
end
end Screen.DuoPass.Film
