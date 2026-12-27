import CrestPassShearExtend
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear

structure Chart (a c k m i j:Nat) (P:Board) : Prop where
  l : 4≤j
  u : j≤m-3
  il : 2≤i
  iu : i<j
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  h1 : P (3*a+(k+1))
  mid : ∀ t, m<t→t≤k→P (3*a+t)
  a0 : P (4*a)
  cap : ∀ z,P z→z≤4*a

variable (s : Bounds a c k m) (h : Chart a c k m i j P)
include s h

theorem Chart.spell (g:∀ n,3+2*n+3=m → run a k n (openAt (joint a k P m) (joint a k P (m-1)) (joint a k P (m-2)) 7) P) :
    Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have d:pop (CrestPass.hole a P) (m+1) (k+1)=0:=pop0 (fun z l u p=>p (h.mid _ l (by omega)))
  refine readBoard s.toSize s.e (by omega) h.f h.q0 h.cap (by omega) ?_
  intro n r e t _
  rw [d] at t
  simp [CrestPass.rim] at t;subst r
  rw [onB.mpr h.a0,header,show 3+2*n+1=m-2 by omega,show 3+2*n+2=m-1 by omega,e]
  exact g _ e

theorem Chart.word (l:1≤t) (u:t≤m) {p q:Bool}
    (b : P (3*a+t) ↔ p=true) (e:P (3*a+(k+t)) ↔ q=true) :
    joint a k P t=⟨p,true,q,true⟩:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  simp only [joint, Joint.mk.injEq, Nat.add_assoc]
  refine ⟨Bool.eq_iff_iff.mpr ?_,?_,Bool.eq_iff_iff.mpr ?_,?_⟩
  · rw [onB];exact b
  · exact onB.mpr (h.f.haveAt _ (by omega) (by omega))
  · rw [onB];exact e
  exact onB.mpr (h.f.haveAt _ (by omega) (by omega))

theorem Chart.one : joint a k P 1=behindH:=by
  have :=s.l
  exact h.word s (by omega) (by omega) (iff_of_false h.q1 (by decide)) (iff_of_true h.h1 rfl)

theorem Chart.small (l:2≤t) (u:t≤m) (g:P (3*a+(k+t))) : joint a k P t∈chars:=by
  by_cases b:P (3*a+t)
  · have q:joint a k P t=solid:=h.word s (by omega) u (iff_of_true b rfl) (iff_of_true g rfl)
    rw [q];decide
  have q:joint a k P t=behindH:=h.word s (by omega) u (iff_of_false b (by decide)) (iff_of_true g rfl)
  rw [q];decide

omit s in
theorem Chart.weight (l:j<t) (r:Nat) (v:t-1≤r) (w:j<r)
    (q:∀ z,2≤z→z<t→(P (3*a+z) ↔ z≠i ∧ z≠j ∧ z≠r))
    (g:∀ z,1≤z→z<t→P (3*a+(k+z))) : CrestPass.remains a k P (t-1)=if r=t-1 then 3 else 2:=by
  have :=h.il;have :=h.l;have :=h.iu
  unfold CrestPass.remains
  rw [pop0 (l:=k+1) (by
    intro z a b p;apply p;rw [show z=k+(z-k) by omega];exact g _ (by omega) (by omega)),Nat.add_zero]
  by_cases b:r=t-1
  · rw [ite_eq_left b,grow _ (by omega),bit1
        (show CrestPass.hole a P (t-1) by unfold CrestPass.hole;rw [q _ (by omega) (by omega)];omega)]
    rw [Incline.double (i:=i) (x:=j) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro z l u;rw [CrestPass.hole,q _ l (by omega)];omega)]
  rw [ite_eq_right b]
  exact Incline.double (i:=i) (x:=j) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro z l u;rw [CrestPass.hole,q _ l (by omega)];omega)

#print axioms Chart.weight

end Shear
end
end Screen.DuoPass.FifthHigh
