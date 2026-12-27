import FanFifthEdging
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

theorem Pool.tide (s : Bounds a c k m) (p : Pool a c k m P) (n:¬P (2*a+(k+m))) (high:P (3*a+(m-2))) :
    Answer a c P (2*a+(k+(m-1))) (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=s.odd
  have o:=p.strong n
  let R:=Interval.duo a c P (2*a+(k+(m-1))) (3*a+(m+1))
  have diag (z) (h:z<k+m-1) : R (2*a+z) :=
    ⟨⟨p.d z (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have q (z) (h:z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠m+1 ∧ z<k+m-1 := by
    unfold R Interval.duo cut D;rw [and_assoc];apply and_congr_right;intro _;omega
  have cap (z) (h:R z):z≤4*a:=(p.tail _ h.1.1).resolve_right (fun h₁=>h.2 (by unfold D;omega))
  have few:pop (CrestPass.hole a R) (m+1) (k+1)=1:=by
    apply popSingle (x:=m+1) (by omega) (by omega)
    · exact fun v=>v.2 (.inl rfl)
    intro z l u b;apply Classical.byContradiction;intro g
    exact b ((q _ (by omega)).mpr ⟨p.center _ (by omega) (by omega),by omega⟩)
  obtain ⟨r,eqr⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  have v : (outside m (Profile.slot a R) r 3,1) ∈ rim := by
    rw [←few,←eqr,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ (by rw [eqr,few];omega)
    intro j l u
    unfold Profile.slot;rw [onB.mpr (diag _ (by omega))]
    cases ink R (3*a+j) <;> decide
  have row (j) (l:1≤j) (h:j≤m-2) :
      joint a k R j=if ink P (3*a+j) then solid else behindH := by
    have h₀:P (3*a+(k+j)):=by
      by_cases t:j≤2
      · exact p.h j l t
      exact o.high _ (by omega) h
    have d:ink R (3*a+j)=ink P (3*a+j):=by
      apply Bool.eq_iff_iff.mpr;rw [onB,onB,q _ (by omega),and_iff_left (by omega)]
    unfold joint;rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k,d,
      onB.mpr (diag _ (by omega)),onB.mpr (diag _ (by omega)),
      onB.mpr ((q (k+j) (by omega)).mpr ⟨h₀,by omega⟩)]
    cases ink P (3*a+j) <;> rfl
  have head (j) (l:m-1≤j) (h:j≤m) : joint a k R j=⟨true,true,false,false⟩ := by
    unfold joint;rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k,
      onB.mpr ((q j (by omega)).mpr ⟨p.qh _ l h,by omega⟩),onB.mpr (diag _ (by omega)),
      offB.mpr (show ¬R (3*a+(k+j)) by rw [q _ (by omega)];omega),
      offB.mpr (show ¬R (2*a+(k+j)) by
        intro v;rcases show j=m ∨ j=m-1 by omega with rfl|rfl
        · exact n v.1.1
        exact v.1.2 (.inl rfl))]
  refine ⟨p.d _ (by omega),⟨p.center _ (by omega) (by omega),by unfold D;omega⟩,
    (lowerBoard s.toSize (CrestWord.certify eqr len)
      ((p.f.keep s.toSize (by omega)).keep s.toSize (by omega)) cap).mp (calculate.mpr ?_)⟩
  have hd:header b (joint a k R) (outside m (Profile.slot a R) r 3)=125:=by
    rw [header,len,show 3+2*b+2=m-1 by omega,show 3+2*b+1=m-2 by omega,
      head m (by omega) (by omega),head (m-1) (by omega) (by omega),row _ (by omega) (by omega),onB.mpr high]
    have z: outside m (Profile.slot a R) r 3=15 ∨ outside m (Profile.slot a R) r 3=16:=by simp [rim] at v;omega
    rcases z with z|z <;> rw [z] <;> decide +kernel
  change CrestRead.inside (joint a k R) (Profile.tip a R) b
    (header b (joint a k R) (outside m (Profile.slot a R) r 3))=1
  rw [hd,Profile.tip,onB.mpr (show R (2*a) from diag 0 (by omega)),
    onB.mpr (show R (3*a) from (q 0 (by omega)).mpr ⟨p.q0,by omega⟩),offB.mpr (show ¬R (4*a) from fun h=>p.a0 h.1.1)]
  refine tideRead b _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · have w:=(o.twin (3+2*b) (by omega) (by omega) (by omega)).mpr (by
      rw [show 3+2*b+1=m-2 by omega];exact high)
    rw [row _ (by omega) (by omega),onB.mpr w];decide
  · rw [row _ (by omega) (by omega),offB.mpr p.q1];rfl
  · rw [row _ (by omega) (by omega),onB.mpr p.two];rfl
  · rw [row _ (by omega) (by omega),onB.mpr o.b];rfl
  · rw [row _ (by omega) (by omega),offB.mpr o.e];rfl
  intro j l h e
  have v:ink P (3*a+j)=ink P (3*a+(j+1)):=Bool.eq_iff_iff.mpr (by
    rw [onB,onB,o.twin j l (by omega) e])
  rw [row j (by omega) (by omega),row (j+1) (by omega) (by omega),v]
  split <;> decide

end
end Screen.DuoPass.FanFifth
