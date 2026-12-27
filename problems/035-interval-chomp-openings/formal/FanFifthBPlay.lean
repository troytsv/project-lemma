import FanFifthBPair
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

variable {t g z : Nat}
theorem Dock.play (s : Bounds a c k m) (b : Dock a c k m t P)
    (reply : ∀ {Q}, Dock a c k m t Q → (∀ z, Q z → P z) → (∀ z, z≤4*a → (Q z ↔ P z)) →
      ∀ x, x≤4*a → ¬goodAt a c off Q x) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  suffices ∀ {Q}, Dock a c k m t Q → (∀ z, Q z → P z) → (∀ z, z≤4*a → (Q z ↔ P z)) →
      Loss a c off Q from this b (fun _=>id) (fun _ _=>Iff.rfl)
  intro Q h sub low
  induction w : count Q (5*a) using Nat.strongRecOn generalizing Q with
  | ind n ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases u : x≤4*a
    · exact reply h sub low x u ⟨p,r⟩
    obtain ⟨y,q,band,eq⟩:=h.toBand.mate s (by omega) p
    have dec:=size_down (Q:=duo a c Q x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by have :=h.top _ p;omega)
    refine (Interval.recursion.mp r).2 ⟨y,q,ih _ (w ▸ dec) (Q:=duo a c Q x y)
      ⟨band,(eq _ (by omega)).mpr h.q0,(eq _ (by omega)).mpr h.q1,
       (eq _ (by omega)).mpr h.q5,?_,fun z l v f=>(eq _ (by omega)).mpr (h.mid z l v f)⟩
      (fun z p=>sub z p.1.1) (fun z v=>(eq z v).trans (low z v)) rfl⟩
    unfold Narrow.even
    rw [popEq (Q:=CrestPass.hole a Q) (by intro z l r;exact not_congr (eq _ (by omega)))]
    exact h.even

theorem matched (s : Bounds a c k m) (b : Dock a c k m 0 P)
    (p2:P (3*a+2)) (a0:¬P (4*a)) (hm:¬P (3*a+k+m)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply b.play s
  intro Q d sub eq x u
  have no : ¬Q (4*a) := fun p=>a0 (sub _ p)
  have nh : ¬Q (3*a+k+m) := fun p=>hm (sub _ p)
  by_cases l : x≤3*a
  · exact Narrow.allLow s d.f d.q0 d.q1 (d.mid _ (by omega) (by omega) (by omega)) _ l
  have p1 (j) (l:2≤j) (v:j≤k+2) (p:Q (3*a+j)) : Answer a c Q (3*a+j) (3*a+1) := by
    refine ⟨p,⟨d.q1,by unfold D;omega⟩,Narrow.bare s (holdDuo s d.f (by omega) (by omega))
      ⟨⟨d.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (.inr (iff_of_false (fun e=>no e.1.1) (fun e=>nh e.1.1)))
      (Narrow.two (by omega) (by omega) (by omega) (by omega) p d.q1 (by omega) d.even c)
      (d.few s (by omega) (by omega) (by omega) (by omega))⟩
    intro z p
    have :=d.top _ p.1.1
    rw [duo_eq] at p
    have :=p.2;unfold Gone D at this;omega
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases one : i=1
  · subst i; exact ((p1 2 (by omega) (by omega) ((eq _ (by omega)).mpr p2)).flip (by unfold D;omega)).reject
  rintro ⟨p,r⟩
  by_cases v:i≤k+2
  · exact (p1 _ (by omega) v p).reject ⟨p,r⟩
  have ans:=d.settle s (by omega) u p (by omega) (by omega) d.q5 (by omega) (by omega)
    (iff_of_false (fun e=>no e.1.1) (fun e=>nh e.1.1)) (j:=5) (by unfold stop;omega) (by omega)
    (by intro z p h;have :=d.top _ p;unfold Gone D;omega)
  exact ans.reject ⟨p,r⟩
#print axioms matched
end Ends
end
end Screen.DuoPass.FanFifth
