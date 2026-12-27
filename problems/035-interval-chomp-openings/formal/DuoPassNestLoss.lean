import DuoPassNestHard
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

namespace Loom
variable (s:Bounds a c k m) (h:Loom a c k m i P)
include s h


theorem loss : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction v : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
  have :=h.iu;have :=h.il;have :=h.ie
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  have :=h.cap _ p
  have close (y) (_:cut a c P x y) (w:Loom a c k m i (duo a c P x y)) :
      Loss a c off (duo a c P x y) := by
    have dec:=size_down (Q:=duo a c P x y) (fun _ q=>q.1.1) p (fun q=>q.1.2 (.inl rfl))
      (5*a) (by omega)
    exact ih _ (v ▸ dec) w rfl
  have paired {y} (q:P y) (d:Duo a k i x y) : False := by
    have q':cut a c P x y:=⟨q,by unfold Duo Wing at d;unfold D;omega⟩
    exact (Interval.recursion.mp r).2 ⟨_,q',close _ q' (h.keep s p q d)⟩
  by_cases z:x≤3*a
  · exact h.low s z ⟨p,r⟩
  by_cases z:x=3*a+1
  · subst x
    by_cases e:ys a k P%2=0
    · exact h.lower s e ⟨p,r⟩
    obtain ⟨y,l,u,b⟩:=popPoint (by change ys a k P≠0;omega : pop P (4*a+k+1) (5*a)≠0)
    exact (h.pairY s (by omega) b (by omega)).reject ⟨p,r⟩
  by_cases z:x<3*a+i
  · obtain ⟨y,l,u,q,d⟩:=h.qp.mate (by omega) z p h.ie
    exact paired q (.inl ⟨by omega,z,l,u,d⟩)
  by_cases z:x<4*a
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases e:ys a k (cut a c P (3*a+j))%2=0
    · exact (h.left s (by omega) (by omega) p e).reject ⟨p,r⟩
    exact h.hard s (by omega) (by omega) p (by omega) close ⟨p,r⟩
  by_cases z:x=4*a+1
  · subst x
    obtain ⟨b,w⟩:=h.stock s
    let j:=if b=m+1 then m+2 else m+1
    have v':m<j ∧ j≤k ∧ j≠b:=by unfold j;split <;> omega
    have e:ys a k (cut a c P (3*a+j))%2=0:=by
      unfold ys;rw [pop0 (by intro y l u q;exact q.2 (by unfold D;omega))]
    exact ((h.left s (by omega) (by omega) (w j v'.1 v'.2.1 v'.2.2) e).flip
      (by unfold D;omega)).reject ⟨p,r⟩
  by_cases z:x<4*a+i
  · obtain ⟨y,l,u,q,d⟩:=h.xp.mate (by omega) z p h.ie
    exact paired q (.inr (.inl ⟨by omega,z,l,u,d⟩))
  by_cases e:ys a k P%2=0
  · obtain ⟨y,l,u,q,d⟩:=popOther (by omega : 4*a+k+1≤x) (by omega : x<5*a) p e
    have :=h.cap _ q
    exact paired q (.inr (.inr (by omega)))
  exact ((h.pairY s (by omega) p (by omega)).flip (by unfold D;omega)).reject ⟨p,r⟩
end Loom
#print axioms Loom.loss
end Nest
end
end Screen.DuoPass.Film
