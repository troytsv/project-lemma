import FanFifthRowsBack
import EdgeFifthShift
import ForkDryOdd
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

theorem duel (no : ¬P (3*a+2)) (t : ∀ z,P z → 4*a+1<z → 4*a+k<z) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have high:=h.hi a (by omega) (by omega)
  rw [show 3*a+a=4*a by omega] at high
  have low : Answer a c P (3*a+1) (5*a) := by
    let R:=duo a c P (3*a+1) (5*a)
    refine ⟨h.head,⟨h.top,by unfold D;omega⟩,sync (P:=R) s
      ⟨kept s.toSize h.f (by omega) (by omega),⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩,
       fun j l u=>⟨⟨h.hi _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
       ?_,?_,?_⟩ (fun z=>z.1.2 (.inl rfl)) (fun z=>no z.1.1)
       (iff_of_true ⟨⟨high,by unfold D;omega⟩,by unfold D;omega⟩
         ⟨⟨h.hi _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)⟩
    · intro z p l;have :=h.cap _ p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
    · unfold R duo
      rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+1)))
          (by intro z l u;exact not_congr (and_iff_left (by unfold D;omega))),
          ←Narrow.toggle (by omega) (by omega) h.head c]
      have :=h.hole;unfold hs at this;omega
    rw [popEq (Q:=P) (by
        intro z l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro v
        have :=h.cap _ v;unfold Gone D;omega)]
    exact h.high
  have fall (y) (l:4*a+k<y) (u:y<5*a) (v:P y) : Loss a c off (duo a c P y (5*a)) := by
    obtain ⟨stay,f,b,ys,hs⟩:=h.cutTwo s v l u
    exact Middle.solo s f ((stay _ (by omega)).mpr h.low) ((stay _ (by omega)).mpr h.head)
      (fun z=>no z.1.1) ((stay _ (by omega)).mpr h.tip)
      (fun z p l=>⟨t z p.1.1 l,b _ p⟩) ((stay _ (by omega)).mpr high)
      ((stay _ (by omega)).mpr (h.hi _ (by omega) (by omega))) hs ys
  refine h.reject s ?_ low.reject ?_ fall
  · intro i l u p
    have : i≠2:=fun r=>no (by rw [←r];exact p)
    have d:=h.hole;unfold hs at d
    rw [Rim.popAdd _ (by omega : 1≤3) (by omega),grow _ (by omega),
      bit1 (show CrestPass.hole a P 2 from no),grow _ (by omega),
      bit0 (show ¬CrestPass.hole a P 1 from fun v=>v h.head),pop0 (by intros;omega),
      Rim.popAdd _ (by omega : 3≤m+1) (by omega),
      pop0 (l:=m+1) (by intro z l u p;exact p (h.hi z l (by omega)))] at d
    have t' : pop (CrestPass.hole a P) 3 (m+1)+pop (fun j=>P (3*a+j)) 3 (m+1)=m+1-3 :=
      Narrow.sumPop (fun j=>P (3*a+j)) 3 (m+1)
    obtain ⟨j,jl,ju,q,w⟩:=popOther (P:=fun j=>P (3*a+j)) (by omega : 3≤i) (by omega : i<m+1) p (by omega)
    obtain ⟨z,zl,zu,v,g,b⟩ : ∃ z,3≤z ∧ z≤m ∧ P (3*a+z) ∧ z≠i ∧ (i=m ∨ z=m ∨ ¬P (3*a+m)) := by
      by_cases r : i=m ∨ ¬P (3*a+m)
      · exact ⟨j,jl,by omega,q,w,by rcases r with a|a;exact .inl a;exact .inr (.inr a)⟩
      exact ⟨m,by omega,by omega,Classical.byContradiction (fun h=>r (.inr h)),fun e=>r (.inl e.symm),.inr (.inl rfl)⟩
    have e : cut a c P (3*a+i) (3*a+z):=⟨v,by unfold D;omega⟩
    rintro ⟨_,r⟩
    refine (Interval.recursion.mp r).2 ⟨_,e,Stop.Small.loss s
      ⟨kept s.toSize h.f (by omega) (by omega),
       ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩,
       ⟨⟨h.head,by unfold D;omega⟩,by unfold D;omega⟩,fun x=>no x.1.1,
       fun z l u=>⟨⟨h.hi _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
       ⟨⟨h.tip,by unfold D;omega⟩,by unfold D;omega⟩,
       ⟨⟨h.top,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩⟩
    · intro y r
      by_cases w : y≤4*a+1 ∨ y=5*a
      · exact w
      have :=t _ r.1.1 (by omega);have :=h.cap _ r.1.1
      have vm : P (3*a+m) :=ZeroRead.below s h.f r.1.1 (by unfold D;omega) (by omega)
      have c' : i=m ∨ z=m:=b.imp_right fun e=>e.resolve_right (fun f=>f vm)
      have :=r.1.2;have :=r.2;unfold D at *;omega
    rw [←Narrow.toggle (by omega) (by omega) e c,←Narrow.toggle (by omega) (by omega) p c]
    have :=h.hole;unfold hs at this;omega
  intro y l u p
  by_cases w:y=5*a
  · subst y;exact (low.flip (by unfold D;omega)).reject
  exact fun r=>(Interval.recursion.mp r.2).2 ⟨_,⟨h.top,by unfold D;omega⟩,fall _ l (by omega) p⟩
#print axioms duel
end Crown
end
end Screen.DuoPass.FanFifth
