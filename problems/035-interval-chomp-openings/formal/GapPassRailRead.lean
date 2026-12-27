import GapPassRail
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Rail

theorem terminal (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (cap : ∀ z, P z → z≤4*a)
    (l : 4≤i) (o : i%2=0) (u : i<n) (j₀ : j=0 ∨ 3≤j) (j₁ : j<n) (ne : i≠j)
    (q : ∀ x, 2≤x → x<k+n → (P (3*a+x) ↔ x≠n ∧ x≠i ∧ x≠j ∧ (x≠2 ∨ j=0)))
    (w : P (4*a) ↔ ¬P (3*a+k+n)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have h (z) (v:1≤z) (w:z<n) : P (3*a+k+z):=by
    rw [Nat.add_assoc];exact (q _ (by omega) (by omega)).mpr (by omega)
  have v : pop (CrestPass.hole a P) (n+1) (k+1)=0:=
    pop0 (fun j l u p=>p ((q _ (by omega) (by omega)).mpr (by omega)))
  refine readBoard s.toSize s.e (by omega) f q0 cap (by omega) ?_
  intro m t b d _
  rw [v] at d
  simp only [rim,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at d
  have e:t=7:=by omega
  subst t
  have sig (z) (v:3≤z) (l:z<n): joint a k P z=pulse i j z:=by
    unfold pulse
    split
    · simp only [joint,behindH,Joint.mk.injEq,onB,offB]
      exact ⟨mt (q _ (by omega) (by omega)).mp (by omega),f.haveAt _ (by omega) (by omega),
        h _ (by omega) l,f.haveAt _ (by omega) (by omega)⟩
    simp only [joint,solid,Joint.mk.injEq,onB]
    exact ⟨(q _ (by omega) (by omega)).mpr (by omega),f.haveAt _ (by omega) (by omega),
      h _ (by omega) l,f.haveAt _ (by omega) (by omega)⟩
  refine cycle m l o j₀ ne (fun _ u v=>sig _ u (by omega)) ?_ ?_ ?_
  · unfold nick
    split <;> rename_i hyp <;> simp only [decide_eq_true_eq] at hyp
    · simp only [joint,behindH,Joint.mk.injEq,onB,offB]
      exact ⟨mt (q _ (by omega) (by omega)).mp (by omega),f.haveAt _ (by omega) (by omega),
        h _ (by omega) (by omega),f.haveAt _ (by omega) (by omega)⟩
    simp only [joint,solid,Joint.mk.injEq,onB]
    exact ⟨(q _ (by omega) (by omega)).mpr (by omega),f.haveAt _ (by omega) (by omega),
      h _ (by omega) (by omega),f.haveAt _ (by omega) (by omega)⟩
  · simp only [joint,behindH,Joint.mk.injEq,onB,offB]
    exact ⟨q1,f.haveAt _ (by omega) (by omega),h _ (by omega) (by omega),
      f.haveAt _ (by omega) (by omega)⟩
  have edge : joint a k P n=if ink P (4*a) then Profile.pair else behindH := by
    split <;> rename_i hyp <;> simp only [onB] at hyp
    · simp only [joint,Profile.pair,Joint.mk.injEq,onB,offB]
      exact ⟨mt (q _ (by omega) (by omega)).mp (by omega),f.haveAt _ (by omega) (by omega),
        w.mp (by assumption),f.haveAt _ (by omega) (by omega)⟩
    simp only [joint,behindH,Joint.mk.injEq,onB,offB]
    exact ⟨mt (q _ (by omega) (by omega)).mp (by omega),f.haveAt _ (by omega) (by omega),
      Classical.byContradiction (mt w.mpr (by assumption)),f.haveAt _ (by omega) (by omega)⟩
  rw [header,b,edge,sig _ (by omega) (by omega),sig _ (by omega) (by omega)]
  apply advance (f:=enter (ink P (4*a))) (by omega) (by omega) o ne
  rw [show left i (3+2*m+2)=true by unfold left;rw [decide_eq_true_eq];omega,
    show left j (3+2*m+2)=nick j by unfold left nick;apply decide_eq_decide.mpr;omega]
  exact head _ _
#print axioms terminal
end Rail
end
end Screen.Coast.GapPass
