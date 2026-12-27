import FanFifthTide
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

theorem Pool.trick (s : Bounds a c k m) (p : Pool a c k m P) (n:¬P (2*a+(k+m))) (v:P x)
    (l:x=3*a ∨ x=3*a+2) : Answer a c P x (2*a+4) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=s.odd
  have o:=p.strong n
  let R:=Interval.duo a c P x (2*a+4)
  have diag (z) (h:z<k+m) : R (2*a+z) ↔ z≠4 := by
    unfold R Interval.duo cut D;rw [and_iff_right (p.d z h)];omega
  have q (z) (h:z<a) : R (3*a+z) ↔ P (3*a+z) ∧ 3*a+z≠x ∧ (z<4 ∨ k+4<z) := by
    unfold R Interval.duo cut D;rw [and_assoc];apply and_congr_right;intro _;omega
  have cap (z) (h:R z):z≤4*a:=(p.tail _ h.1.1).resolve_right (fun h₁=>h.2 (by unfold D;omega))
  obtain ⟨r,eqr⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  have slots : outside m (Profile.slot a R) r 3=6:=by
    apply normal;intro j b h;rw [slotLit,diag _ (by omega),q _ (by omega)];omega
  have row (j) (b:1≤j) (u:j≤m-2) :
      joint a k R j=⟨ink R (3*a+j),decide (j≠4),decide (4<j),true⟩ := by
    unfold joint;rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    simp only [Joint.mk.injEq,true_and,onB]
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,(diag _ (by omega)).mpr (by omega)⟩
    · rw [onB,diag _ (by omega),decide_eq_true_eq]
    rw [onB,q _ (by omega),decide_eq_true_eq]
    exact ⟨fun h=>by have :=h.2;omega,fun h=>⟨o.high j (by omega) u,by omega⟩⟩
  have clear (j) (b:4≤j) (u:j≤m) : ¬R (3*a+j):=by rw [q _ (by omega)];omega
  have fill (j) (b:5≤j) (u:j≤m-2) : joint a k R j=behindH := by
    rw [row _ (by omega) u,offB.mpr (clear _ (by omega) (by omega)),
      decide_eq_true (by omega : j≠4),decide_eq_true (by omega:4<j)]
    rfl
  have head (j) (b:m-1≤j) (u:j≤m) :
      joint a k R j=⟨false,true,false,decide (j≠m)⟩ := by
    unfold joint;rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k,
      offB.mpr (clear _ (by omega) (by omega)),onB.mpr ((diag j (by omega)).mpr (by omega)),
      offB.mpr (show ¬R (3*a+(k+j)) from fun v=>p.hm _ b u v.1.1)]
    by_cases e:j=m
    · subst j;rw [offB.mpr (show ¬R (2*a+(k+m)) from fun v=>n v.1.1),
        decide_eq_false (by omega : ¬m≠m)]
    rw [onB.mpr ((diag _ (by omega : k+j<k+m)).mpr (by omega)),decide_eq_true e]
  refine ⟨v,⟨p.d _ (by omega),by unfold D;omega⟩,
    (lowerBoard s.toSize (CrestWord.certify eqr len)
      ((p.f.keep s.toSize (by omega)).keep s.toSize (by omega)) cap).mp (calculate.mpr ?_)⟩
  have hd:header b (joint a k R) 6=128:=by
    rw [header,len,show 3+2*b+2=m-1 by omega,show 3+2*b+1=m-2 by omega,
      head m (by omega) (by omega),head (m-1) (by omega) (by omega),fill _ (by omega) (by omega),
      decide_eq_true (by omega:m-1≠m),decide_eq_false (by omega:¬m≠m)]
    decide +kernel
  change CrestRead.inside (joint a k R) (Profile.tip a R) b
    (header b (joint a k R) (outside m (Profile.slot a R) r 3))=1
  rw [slots,hd,Profile.tip,onB.mpr (show R (2*a) from (diag 0 (by omega)).mpr (by omega)),
    offB.mpr (show ¬R (4*a) from fun w=>p.a0 w.1.1)]
  refine trickRead b _ _ (by omega) (.inl rfl) ?_ ?_ ?_ ?_ (fun _ b h=>fill _ b (by omega))
  · rw [row _ (by omega) (by omega),offB.mpr (show ¬R (3*a+1) from fun v=>p.q1 v.1.1)]
    rfl
  · rw [row _ (by omega) (by omega)]
    rcases l with rfl|rfl
    · rw [offB.mpr (show ¬R (3*a) from fun v=>v.1.2 (.inl rfl)),
        onB.mpr ((q 2 (by omega)).mpr ⟨p.two,by omega⟩)];rfl
    rw [onB.mpr (show R (3*a) from (q 0 (by omega)).mpr ⟨p.q0,by omega⟩),
      offB.mpr (show ¬R (3*a+2) from fun v=>v.1.2 (.inl rfl))];rfl
  · rw [row _ (by omega) (by omega),onB.mpr ((q 3 (by omega)).mpr ⟨o.b,by omega⟩)];rfl
  rw [row _ (by omega) (by omega),offB.mpr (clear 4 (by omega) (by omega))];rfl

end
end Screen.DuoPass.FanFifth
