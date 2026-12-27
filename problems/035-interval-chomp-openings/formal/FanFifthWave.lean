import FanFifthPool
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

def ample (a k m x : Nat) := (3*a+2≤x ∧ x≤3*a+(m-2)) ∨ (3*a+k+3≤x ∧ x≤3*a+k+(m-2))
theorem Pool.wipe (s : Bounds a c k m) (p : Pool a c k m P) (v:P x)
    (l:x=2*a+(k+m) ∨ ample a k m x)
    (d:x=3*a+2 → P (2*a+(k+m))) :
    Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold ample at l
  let R:=Interval.duo a c P x (3*a+(m+1))
  have ok (z) (u:2*a≤z) (h:z<3*a+k+m) : R z ↔ P z ∧ z≠x ∧ z≠3*a+(m+1) := by
    unfold R Interval.duo cut D;rw [and_assoc];apply and_congr_right;intro _;omega
  have cp (z) (h:R z):z≤4*a := by
    exact (p.tail z h.1.1).resolve_right (fun w=>h.2 (by unfold D;omega))
  have endV:pop (CrestPass.hole a R) (m+1) (k+1)=1:=by
    apply popSingle (x:=m+1) (by omega) (by omega)
    · exact fun h=>h.2 (.inl rfl)
    intro z a₁ a₂ t
    apply Classical.byContradiction;intro g
    exact t ((ok _ (by omega) (by omega)).mpr ⟨p.center _ (by omega) (by omega),by omega⟩)
  refine ⟨v,⟨p.center _ (by omega) (by omega),by unfold D;omega⟩,Sound.read (P:=R) s
    ⟨(p.f.keep s.toSize (by omega)).keep s.toSize (by omega),fun _ h=>(ok _ (by omega) (by omega)).mpr
      ⟨p.d _ h,by omega⟩,fun _ v=>.inl (cp _ v),fun v=>p.a0 v.1.1,
      (ok _ (by omega) (by omega)).mpr ⟨p.q0,by omega⟩,fun v=>p.q1 v.1.1,?_,
      fun _ l h=>(ok _ (by omega) (by omega)).mpr ⟨p.qh _ l h,by omega⟩,
      fun _ l h=>(ok _ (by omega) (by omega)).mpr ⟨p.h _ l h,by omega⟩,
      fun _ l h v=>p.hm _ l h v.1.1⟩ cp (by omega) ?_⟩
  · intro no
    have q:3*a+2≠x:=by
      intro t
      exact no ((ok _ (by omega) (by omega)).mpr ⟨d t.symm,by omega⟩)
    exact (ok _ (by omega) (by omega)).mpr ⟨p.two,by omega⟩
  have e:=p.ev
  rw [endV];unfold faint at e ⊢
  rcases l with rfl|g
  · rw [meterEq (a:=a) (k:=k) (Q:=P) (P:=R) m (by
      intro z h;rw [ok _ (by omega) (by omega),and_iff_left (by omega)]),
      offB.mpr (show ¬R (2*a+(k+m)) from fun p=>p.1.2 (.inl rfl))]
    rw [onB.mpr v] at e;exact e
  have h:=meterLoss (Q:=R) s v (by omega) (by
    intro z l;rw [ok _ (by omega) (by omega),and_iff_left (by omega:z≠3*a+(m+1))])
  rw [show ink R (2*a+(k+m))=ink P (2*a+(k+m)) by
    apply Bool.eq_iff_iff.mpr;rw [onB,onB,ok _ (by omega) (by omega),and_iff_left (by omega)]]
  omega

end
end Screen.DuoPass.FanFifth
