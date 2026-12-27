import FanFifthFord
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

theorem northM (s : Bounds a c k m) (f : Room a c (3*a) P) (h0 : P (3*a))
    (h1 : ¬P (3*a+1)) (e : P (3*a+(k+(m-1))))
    (d : pop P (3*a+2) (3*a+(m-3)+1)%2=0) :
    Answer a c P (2*a+(k+m)) (2*a+(m-2)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine river s f h0 (by omega) (by omega) (by omega) (by omega) ?_
  intro n R hn w
  let g:=joint a k R
  have v (j) (p:1≤j) (b:j≤m-3) : g j=⟨ink P (3*a+j),true,false,true⟩ := by
    unfold g;rw [w.here _ p (by omega),decide_eq_true (by omega : j<m-2),
      decide_eq_true (by omega : j≠m-2),decide_eq_true (by omega : j≠m),
      decide_eq_false (by omega : ¬(m-2<j ∧ j<m))];simp
  apply Clock.read (P:=R) (a:=a) (k:=k) goodM n m _ (by omega)
  · intro j p u;change g j ∈ _
    rw [v _ (by omega) (by omega)];cases ink P (3*a+j) <;> decide
  · intro j p u;change space (g j).u=_
    rw [v _ (by omega) (by omega),ite_eq_right (by omega : j≠m)];rfl
  · change (g 2,g 1) ∈ _
    rw [v 2 (by omega) (by omega),v 1 (by omega) (by omega),offB.mpr h1]
    cases ink P (3*a+2) <;> decide
  rw [show 3+2*n=m-3 by omega,w.level,d,ite_eq_right (by omega : ¬m≤m-3),header,
    show 3+2*n+3=m by omega,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
    w.here m (by omega) (by omega),w.here (m-1) (by omega) (by omega),
    w.here (m-2) (by omega) (by omega),onB.mpr e]
  simpa [show ¬m<m-2 by omega,show m≠m-2 by omega,show ¬m-1<m-2 by omega,
    show m-1≠m-2 by omega,show m-2<m-1 by omega,show m-1<m by omega,
    show m-1≠m by omega,show m-2≠m by omega,behindH] using sprLast

theorem northQ2 (s : Bounds a c k m) (f : Room a c (3*a) P) (h0 : P (3*a))
    (h1 : ∀ j, 1≤j → j≤m-2 → (P (3*a+j) ↔ j≠1 ∧ j≠2 ∧ j≠4)) :
    Answer a c P (2*a+(k+m)) (2*a+(m-1)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine river s f h0 (by omega) (by omega) (by omega) (by omega) ?_
  intro n R hn w
  have v (j) (p:1≤j) (b:j≤m-2) : joint a k R j=⟨decide (j≠1 ∧ j≠2 ∧ j≠4),true,false,true⟩ := by
    rw [w.here _ p (by omega),decide_eq_true (by omega : j<m-1),
      decide_eq_true (by omega : j≠m-1),decide_eq_true (by omega : j≠m),
      decide_eq_false (by omega : ¬(m-1<j ∧ j<m))]
    simp only [Bool.and_true,Bool.and_false,Joint.mk.injEq,and_true]
    exact Bool.eq_iff_iff.mpr (by rw [onB,h1 _ p b,decide_eq_true_eq])
  have z (j) (p:5≤j) (b:j≤m-2) : joint a k R j=first := by
    rw [v _ (by omega) b,decide_eq_true (by omega : j≠1 ∧ j≠2 ∧ j≠4)];rfl
  have h : header n (joint a k R) 6=66 := by
    rw [header,show 3+2*n+3=m by omega,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
      w.here m (by omega) (by omega),w.here (m-1) (by omega) (by omega),z _ (by omega) (by omega)]
    simp [show ¬m<m-1 by omega,show m≠m-1 by omega,show m-1≠m by omega]
    decide +kernel
  rw [h]
  exact sprDots _ (by omega) (fun _ l h=>z _ l (by omega)) (v _ (by omega) (by omega))
    (v _ (by omega) (by omega)) (v _ (by omega) (by omega)) (v _ (by omega) (by omega))
#print axioms northM
#print axioms northQ2

end
end Screen.DuoPass.FanFifth
