import FinalShelfEven
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


theorem zeroCut (s : Bounds a c k m) (u : Active a c k m j P) :
    Clear a c k P (3*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=u.lead.low
  let R := duo a c P (3*a) (2*a+2)
  have d (z) (l : 2*a≤z) (r : z<3*a) : R z ↔ z≠3*a-1 ∧ z≠2*a+2 := by
    unfold R;rw [duo_eq,u.row z l r];unfold Gone D;omega
  have q (z) (l : 3*a≤z) (r : z≤3*a+k+2) : ¬R z := by
    by_cases e : z=3*a+1
    · subst z;exact fun h => u.lead.first _ (by omega) (by omega) h.1.1
    unfold R;rw [duo_eq];unfold Gone D;omega
  have h (z) (l : k+3≤z) (r : z<k+m+1) : R (3*a+z) ↔ P (3*a+z) := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  have high : hi a k R m=hi a k P m+2 := by
    have b : pop (CrestPass.hole a P) (k+1) (k+3)=0 := by
      apply pop0;intro z l r x
      apply x
      rw [show 3*a+z=3*a+k+(z-k) by omega]
      exact u.head _ (by omega) (by omega)
    unfold hi
    rw [Rim.popAdd _ (j:=k+3) (by omega) (by omega),
        Rim.popAdd (CrestPass.hole a P) (j:=k+3) (l:=k+1) (r:=k+m+1) (by omega) (by omega),
        b,holeEq h,popfull (P:=CrestPass.hole a R) (l:=k+1) (r:=k+3) (fun z l r => q _ (by omega) (by omega))]
    omega
  have f : Ready a c R := (u.f.keep s.toSize (by omega : 2*a≤3*a)).keep s.toSize (by omega)
  have cap : ∀ z, R z → z<4*a := fun _ p => u.cap _ p.1.1
  have tip' : Profile.tip a R=Profile.noQ := by
    simp only [Profile.tip,Profile.noQ,Tip.mk.injEq,onB,offB]
    exact ⟨(d _ (by omega) (by omega)).mpr (by omega),q _ (by omega) (by omega),
      by intro h;have :=cap _ h;omega⟩
  have edge : Edge a k m R Profile.lit Profile.lit Profile.lit := by
    intro i b h
    rw [ite_self,ite_self,slotLit,d (2*a+i) (by omega) (by omega)]
    exact ⟨q _ (by omega) (by omega),by omega⟩
  have val : Loss a c off R := by
    obtain ⟨n,r'⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
    apply (transfer s f cap tip' edge (s':=3) (d:=6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) r').mpr
    have high' :=u.high
    refine blackTrace n ?_ ?_ ?_ ?_ ?_ (by rw [r'];omega)
    · rw [r']
      simp only [joint,lost,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega),
        fun e => u.top e.1.1,by rw [d _ (by omega) (by omega)];omega⟩
    · intro i l r
      simp only [joint,black,Hbit,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega),
        trivial,(d _ (by omega) (by omega)).mpr (by omega)⟩
    · simp only [joint,black,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega),
        q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega)⟩
    · simp only [joint,Joint.mk.injEq,onB,offB]
      exact ⟨q _ (by omega) (by omega),by rw [d _ (by omega) (by omega)];omega,
        q _ (by omega) (by omega),(d _ (by omega) (by omega)).mpr (by omega)⟩
    rw [show 3+2*n+2=m-1 by omega]; exact fun e => u.pen e.1.1
  exact ⟨2*a+2,⟨(u.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _ => .inr (by unfold D;omega),val⟩

#print axioms zeroCut

end UpperShelf
end
end Screen.DuoPass.FifthHigh
