import FanFifthRowsDuel
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
namespace Crown
variable (s : Bounds a c k m) (h : Crown a c k m P)
include s h

theorem pull (l : 3≤j) (u : j≤m) (p : P (3*a+j)) (q : P (3*a+2))
    (ev : ys a k (cut a c P (3*a+j))%2=0) :
    Answer a c P (3*a+j) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+j) (3*a+2)
  have e:cut a c P (3*a+j) (3*a+2):=⟨q,by unfold D;omega⟩
  have cap (z) (r : R z) (w : 4*a+1<z) : 4*a+k<z := by
    have :=h.cap _ r.1.1;have :=r.2;unfold D at this;omega
  have x:R (4*a+1):=⟨⟨h.tip,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨p,e,duel (P:=R) s ⟨kept s.toSize h.f (by omega) (by omega),
    ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨h.head,by unfold D;omega⟩,by unfold D;omega⟩,
    fun z l u=>⟨⟨h.hi _ l u,by unfold D;omega⟩,by unfold D;omega⟩,x,
    ⟨⟨h.top,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ v=>h.cap _ v.1.1,?_,?_,?_⟩ (fun v=>v.2 (.inl rfl)) cap⟩
  · unfold hs R duo
    rw [←Narrow.toggle (by omega) (by omega) e c,←Narrow.toggle (by omega) (by omega) p c]
    have :=h.hole;unfold hs at this;omega
  · rw [popSingle (by omega) (by omega) x]
    intro z l u v;apply Classical.byContradiction;intro t;have :=cap z v (by omega);omega
  unfold ys
  rw [popEq (Q:=cut a c P (3*a+j)) (by
    intro z l u;apply and_iff_left_of_imp;intro v;have :=h.cap _ v.1;unfold D;omega)]
  exact ev

theorem short (q : P (3*a+2)) (cap : ∀ z,P z → z≤4*a+m ∨ z=5*a) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have pair : Answer a c P (3*a+1) (5*a) := by
    have hi:=h.hi a (by omega) (by omega)
    rw [show 3*a+a=4*a by omega] at hi
    refine ⟨h.head,⟨h.top,by unfold D;omega⟩,Narrow.bare (P:=duo a c P (3*a+1) (5*a)) s
      (kept s.toSize h.f (by omega) (by omega))
      ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩ ?_
      (.inr (iff_of_true ⟨⟨hi,by unfold D;omega⟩,by unfold D;omega⟩
        ⟨⟨by rw [Nat.add_assoc];exact h.hi _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩))
      ?_ ?_⟩
    · intro z v;have :=cap _ v.1.1;have :=v.1.2;have :=v.2;unfold D at *;omega
    · unfold duo
      rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+1)))
        (by intro z l u;exact not_congr (and_iff_left (by unfold D;omega))),
        ←Narrow.toggle (by omega) (by omega) h.head c]
      have :=h.hole;unfold hs at this;omega
    rw [pop0 (by intro z l u v;exact v ⟨⟨h.hi _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
    omega
  have mates (j) (l : 3≤j) (u : j≤m) (v : P (3*a+j)) :
      Answer a c P (3*a+j) (3*a+2) := by
    apply h.pull s l u v q
    unfold ys;rw [pop0 (by intro z l u p;have :=cap _ p.1;omega)]
  refine h.reject s ?_ pair.reject ?_ ?_
  · intro i l u p
    by_cases b:i=2
    · subst i
      have d:=h.hole;unfold hs at d
      rw [Rim.popAdd _ (by omega : 1≤3) (by omega),pop0 (r:=3) (by
        intro z l u p;by_cases b:z=1
        · subst z;exact p h.head
        rw [show z=2 by omega] at p;exact p q),
        Rim.popAdd _ (by omega : 3≤m+1) (by omega),
        pop0 (l:=m+1) (by intro z l u p;exact p (h.hi z l (by omega)))] at d
      have t : pop (CrestPass.hole a P) 3 (m+1)+pop (fun j=>P (3*a+j)) 3 (m+1)=m+1-3 :=
        Narrow.sumPop (fun j=>P (3*a+j)) 3 (m+1)
      obtain ⟨j,l,u,v⟩:=popPoint (P:=fun j=>P (3*a+j)) (l:=3) (r:=m+1) (by omega)
      exact ((mates j l (by omega) v).flip (by unfold D;omega)).reject
    exact (mates i (by omega) u p).reject
  · intro x l u p;have :=cap _ p;rw [show x=5*a by omega]
    exact (pair.flip (by unfold D;omega)).reject
  intro y l u p;have :=cap _ p;omega
#print axioms short
end Crown
end
end Screen.DuoPass.FanFifth
