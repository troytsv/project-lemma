import FanFifthRowsWet
import EdgeFifthShift
import ForkDry
import CrestPassMidFront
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
theorem wetLoss (s : Bounds a c k m) (h : Wet a c k m i P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  have g:=h.crown s
  have q2:=(h.q 2 (by omega)).mpr (by omega)
  by_cases b:i=m
  · apply g.short s q2
    intro z p;have :=h.cap _ p;omega
  have last:=(h.q m (by omega)).mpr (by omega)
  have r:=g.pull s (by omega) (by omega) last q2 (by
    unfold ys;rw [pop0 (by intro z l u p;exact p.2 (by unfold D;omega))])
  refine g.reject s ?_ (h.head s h.b (by omega) (by omega)).reject
    (fun y l u v=>((h.head s v l u).flip (by unfold D;omega)).reject) ?_
  · intro j l u v
    by_cases w:j=2
    · subst j;exact (r.flip (by unfold D;omega)).reject
    by_cases t:j=m
    · subst j;exact r.reject
    by_cases y:i<j
    · exact (h.late s y (by omega) v).reject
    apply (g.pull s (by omega) u v q2 ?_).reject
    unfold ys
    rw [popEq (Q:=P) (by intro z l u;apply and_iff_left_of_imp;intro p;have :=h.cap _ p (by omega);unfold D;omega)]
    exact g.high
  intro y l u v
  obtain ⟨stay,f,_,_,_⟩:=g.cutTwo s v l u
  refine Middle.dry (P:=duo a c P y (5*a)) s f h.l h.u
    (fun z w=>(stay _ (by omega)).trans (h.q z w)) ((stay _ (by omega)).mpr h.one)
    (fun _ p=>h.cap _ p.1.1) ?_ ?_ (fun t=>t.2 (.inl rfl))
  · rw [popEq (Q:=P) (by intro z _ u;exact stay _ (by omega))]
    exact h.left
  have :=h.cap _ v (by omega)
  have d:=popDrop (Q:=duo a c P y (5*a)) (by omega : 4*a+k+i+1≤y) u v (by
    intro z l u;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
  have e:=h.right
  rw [grow _ (by omega),bit1 h.b] at e
  rw [grow _ (by omega),bit0 (show ¬duo a c P y (5*a) (5*a) from fun t=>t.2 (.inl rfl))]
  omega

theorem fork (s : Bounds a c k m) (f : Room a c (3*a) P) (l : 3≤i) (u : i≤m)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠i)) (one : P (4*a+1))
    (cap : ∀ z,P z → 4*a+1<z → (4*a+3≤z ∧ z<4*a+i) ∨ (4*a+k+i<z ∧ z≤5*a))
    (left : pop P (4*a+1) (4*a+i)%2=1) (right : pop P (4*a+k+i+1) (5*a+1)%2=1) :
    Loss a c off P := by
  by_cases b:P (5*a)
  · exact wetLoss s ⟨f,l,u,q,one,cap,left,right,b⟩
  exact Middle.dry s f l u q one cap left right b

theorem forkLaw (s : Bounds a c k m) : Middle.ForkLaw a c k m := fun _ _=>fork s

#print axioms fork
#print axioms forkLaw
end
end Screen.DuoPass.FanFifth
