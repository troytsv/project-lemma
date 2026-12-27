import TiltLastZig
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Rich.odd (s : Bounds a c k m) (u : Rich a c k m j P)
    (light : P (4*a-3)) (low : lo a P m%2≠0) : Clear a c k P (3*a-2) := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w;have :=s.e
  let R := duo a c P (3*a-2) (2*a+(m-3))
  have d (z) (r : z<a) : R (2*a+z) ↔ z<k+(m-1) ∧ z≠m-3 := by
    unfold R;rw [duo_eq,u.row _ (by omega) (by omega)];unfold Gone D;omega
  have q (z) (r : z≤k+m) :
      R (3*a+z) ↔ (P (3*a+z) ∧ z<m-3) ∨ z=k+(m-2) := by
    unfold R;rw [duo_eq]
    by_cases b : z=k+(m-2)
    · have h : P (3*a+z) := by rwa [show 3*a+z=4*a-3 by omega]
      exact iff_of_true ⟨h,by unfold Gone D;omega⟩ (.inr b)
    rw [or_iff_left b];apply and_congr_right;intro;unfold Gone D;omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤3*a-2)).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := fun _ p => u.cap _ p.1.1
  have tip' : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨(d 0 (by omega)).mpr (by omega),(q 0 (by omega)).mpr (.inl ⟨u.q,by omega⟩),
      by intro h;have :=cap _ h;omega⟩
  have edge : Edge a k m R lit lit lit := by
    intro i b h;rw [ite_self,ite_self,slotLit,q _ (by omega),d _ (by omega)];omega
  have last (i) (b : m-1≤i) (h : i≤m) : joint a k R i=lost false := by
    simp only [joint,lost,Joint.mk.injEq,onB,offB,Nat.add_assoc]
    rw [q _ (by omega),d _ (by omega),q _ (by omega),d _ (by omega)];omega
  have pen : joint a k R (m-2)=behindH := by
    simp only [joint,behindH,Joint.mk.injEq,onB,offB,Nat.add_assoc]
    rw [q _ (by omega),d _ (by omega),q _ (by omega),d _ (by omega)];omega
  have gap : joint a k R (m-3)=dropD := by
    simp only [joint,dropD,Joint.mk.injEq,onB,offB,Nat.add_assoc]
    rw [q _ (by omega),d _ (by omega),q _ (by omega),d _ (by omega)];omega
  have g (i) (l : 1≤i) (h : i<m-3) : joint a k R i=crown (Qbit a P i) := by
    have e : ink R (3*a+i)=Qbit a P i := by
      by_cases b : P (3*a+i)
      · exact (onB.mpr ((q _ (by omega)).mpr (.inl ⟨b,h⟩))).trans (onB.mpr b).symm
      exact (offB.mpr (fun p=>b p.1.1)).trans (offB.mpr b).symm
    simp only [joint,crown,e,Joint.mk.injEq,onB,offB,Nat.add_assoc]
    rw [d _ (by omega),q _ (by omega),d _ (by omega)];simp only [not_or,not_and]; first | omega | (constructor <;> first | omega | (constructor <;> first | omega | (intro;omega)))
  refine ⟨2*a+(m-3),⟨(u.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _=>.inr (by unfold D;omega),?_⟩
  change Loss a c off R
  obtain ⟨n,r⟩ : ∃ n,3+2*(n+1)+3=m := ⟨(m-8)/2,by omega⟩
  apply (transfer s f cap tip' edge (s':=3) (d:=6) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) r).mpr
  rw [header,last _ (by omega) (by omega),last _ (by omega) (by omega),
    show 3+2*(n+1)+1=m-2 by omega,pen,
    show openAt (lost false) (lost false) behindH 6=122 by decide +kernel,
    CrestRead.inside,show 3+2*n+2=m-3 by omega,gap,g _ (by omega) (by omega)]
  have h : lo a P (3+2*n+1)%2=1 := by
    rw [←u.lowAt s,show m-3=3+2*n+1+1 by omega,loGrow a k,
      show 3+2*n+1+1=m-3 by omega] at low
    have d : (joint a k P (m-3)).q=true :=onB.mpr u.back
    rw [d,show space true=0 by rfl] at low;omega
  have b:=zigBegin (Qbit a P (3+2*n+1))
  rw [loGrow a k] at h
  change (lo a P (3+2*n)+space (Qbit a P (3+2*n+1)))%2=1 at h
  rw [show (1+space (Qbit a P (3+2*n+1)))%2=lo a P (3+2*n)%2 by omega] at b
  apply zigRead n u.lead b (fun i l d=>g i l (by omega))
  intro d
  have :=u.lead.even
  have t : j≤m-3 := by
    apply Nat.le_of_not_gt;intro e;exact u.lead.first _ (by omega) e u.back
  exact onB.mpr ((show j=3+2*n+1 by omega) ▸ u.lead.mem)
#print axioms Rich.odd

end Tilt
end
end Screen.DuoPass.FifthHigh

