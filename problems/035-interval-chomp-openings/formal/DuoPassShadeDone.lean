import DuoPassShadeMiddle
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


theorem loss (e:pop P (4*a+2) (4*a+k+3)%2=0)
    (f:pop P (4*a+k+3) (5*a)%2=0)
    (w:Quiet a c m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction u:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  have :=h.cap _ p
  by_cases l : x≤3*a
  · exact h.low s l ⟨p,r⟩
  have aux {y} (v:cut a c P x y) (t:Shade a c k (duo a c P x y))
      (l:pop (duo a c P x y) (4*a+2) (4*a+k+3)%2=0)
      (q:pop (duo a c P x y) (4*a+k+3) (5*a)%2=0)
      (j:Quiet a c m (duo a c P x y)) : False := by
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl))
      (5*a) (by omega)
    exact (Interval.recursion.mp r).2 ⟨_,v,ih _ (u ▸ dec) t l q j rfl⟩
  by_cases v : 4*a<x
  · have b:=h.above s p v
    have d:=popDrop (Q:=cut a c P x) (by omega:4*a+2≤x) (by omega:x<5*a) p
      (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
    rw [Rim.popAdd P (j:=4*a+k+3) (by omega) (by omega)] at d
    obtain ⟨y,l,u,q,v,f,w⟩:=b.select s (by omega) r
    exact aux q (b.above s q (by omega)) v f w
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases b:j=1
  · subst j;exact (h.pair s f).reject ⟨p,r⟩
  by_cases b:j=2
  · subst j;exact ((h.pair s f).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases b:j≤m
  · exact w _ (by omega) b ⟨p,r⟩
  by_cases t:pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)%2=0
  · exact (h.right s (by omega) (by omega) p t).reject ⟨p,r⟩
  obtain ⟨z,l,u,v⟩:=popPoint (show pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)≠0 by omega)
  have :=v.2;unfold D at this
  have b : P (3*a+(k+3)):=Islands.down s h.f v.1 (by omega) (by unfold D;omega)
  let T:=duo a c P (3*a+j) (3*a+(k+3))
  have low:Shade a c k T:=
    ⟨kept s.toSize h.f (by omega) (by omega),
      fun _ w=>⟨⟨h.full _ w,by unfold D;omega⟩,by unfold D;omega⟩,fun _ r=>h.cap _ r.1.1,
      Narrow.two (by omega) (by omega) (by omega) (by omega) p b (by omega) h.even c⟩
  have cap (z) (q:T z) : z<4*a+k+3 := by
    have :=h.cap z q.1.1;have :=q.2;unfold D at this;omega
  refine aux ⟨b,by unfold D;omega⟩ low ?_ (by rw [pop0 (by intro z l u q;have :=cap z q;omega)]) ?_
  · rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact e
  intro x l u
  exact low.tail s l u (by rw [pop0 (by intro z l u q;have :=cap z q;omega)])

theorem core (two:P (4*a+2)) (e:pop P (4*a+2) (4*a+k+3)%2=0)
    (f:pop P (4*a+k+3) (5*a)%2=0) : Loss a c off P := by
  refine h.loss s e f ?_
  intro j l u
  by_cases b:pop P (4*a+2) (4*a+j)%2=0
  · exact (h.left s (by omega) u b).reject
  by_cases b:pop P (4*a+k+j+1) (5*a)%2=0
  · exact h.tail s l u b
  exact h.odd s two l u (by omega) (by omega)
end Shade
#print axioms Shade.core
end
end Screen.DuoPass.Film
