import CrestPassANorth
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline
open CoastPass
variable {t : Nat}

theorem north (sz : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (h : Fan a c k n i P) (u : t≤n)
    (p : (i<t ∧ ((t=n ∧ y=n+1) ∨ (t<n ∧ y=n+3))) ∨
      (n+2≤i ∧ ¬P (3*a+n) ∧ t=n ∧ ((i=n+2 ∧ y=n+4) ∨ (i≠n+2 ∧ y=n+3)))) :
    Answer a c P (2*a+(k+t)) (2*a+y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.odd;have :=h.atI
  obtain ⟨r,rk⟩:∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,b⟩:∃ m, 3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  refine h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
  refine (lowerBoard sz (CrestWord.certify rk b)
    ((h.f.toReady.keep sz (by omega)).keep sz (by omega)) ?_).mp (calculate.mpr ?_)
  · intro z v
    apply Nat.le_of_not_gt
    intro d
    obtain ⟨t',rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt d)
    have :=h.bound t' v.1.1
    exact v.1.2 (by unfold D;omega)
  let R:=board a c P (k+t) y
  have gd := rowD h.f (k+t) y
  have gq (z) (v : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z<y := by
    constructor
    · intro g
      exact ⟨g.1.1,Nat.lt_of_not_ge fun r=>g.2 (by unfold D;omega)⟩
    rintro ⟨z,b⟩
    exact ⟨⟨z,by unfold D;omega⟩,by unfold D;omega⟩
  have cap : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    exact ⟨(gd _ (by omega)).mpr (by omega),(gq _ (by omega)).mpr
      ⟨(h.q _ (.inl (by omega)) (by omega)).mpr (by omega),by omega⟩,
      fun v=>by have :=h.bound 0 v.1.1;omega⟩
  have mid (z) (a₁ : n<z) (a₂ : z≤n+(1+2*r)) :
      slot a R z=field y z := by
    have letter : R (3*a+z) ↔ z+1=y := by
      rw [gq _ (by omega)]
      by_cases d : z=n+1
      · rw [d]
        exact iff_of_false (fun v=>h.miss v.1) (by omega)
      rw [h.q _ (.inr (by omega)) (by omega)];omega
    by_cases d : z=y
    · rw [field,ite_eq_left d]
      exact slotDark.mpr ⟨fun v=>by have :=letter.mp v;omega,
        fun v=>by have :=(gd z (by omega)).mp v;omega⟩
    have r : R (2*a+z) := (gd _ (by omega)).mpr (by omega)
    rw [field,ite_eq_right d]
    split
    · exact slotBoth.mpr ⟨letter.mpr (by omega),r⟩
    exact slotLit.mpr ⟨fun v=>by have :=letter.mp v;omega,r⟩
  have line (z) (l : 1≤z) (b : z≤n) :
      joint a k R z = northJoint (ink P (3*a+z)) t z := by
    simp only [joint,northJoint,Joint.mk.injEq,Nat.add_assoc]
    refine ⟨Bool.eq_iff_iff.mpr ?_,?_,?_,Bool.eq_iff_iff.mpr ?_⟩
    · rw [onB,onB,gq _ (by omega)]; exact and_iff_left (by omega)
    · rw [onB]; exact (gd _ (by omega)).mpr (by omega)
    · rw [offB,gq _ (by omega)];omega
    rw [onB,decide_eq_true_eq]
    exact (gd _ (by omega)).trans (by omega)
  have low (z) (l : 1≤z) (b : z<3+2*m+2) :
      joint a k R z = northJoint (decide (z≠i)) t z := by
    rw [line _ l (by omega)]
    congr 1
    exact Bool.eq_iff_iff.mpr (by rw [inkOn,decide_eq_true_eq,h.q _ (.inl (by omega)) (by omega)])
  have link : ink P (3*a+n)=ink P (3*a+(3+2*m+2)) :=
    Bool.eq_iff_iff.mpr (by rw [inkOn,inkOn,show 3+2*m+2=n-1 by omega];exact h.link)
  change inside (joint a k R) (tip a R) m (header m (joint a k R) (outside n (slot a R) r 3))=1
  rw [cap,northOutside r (by omega) (y:=y) (by omega) mid]
  rcases p with g|g
  · exact northRead m (by omega) (by omega) g.1 (by omega) (by omega) low
      (line _ (by omega) (by omega)) (by rw [b,line _ (by omega) (by omega),link])
      (by split <;> first | omega | split <;> omega)
  have last : joint a k R n = lastN := by
    rw [line _ (by omega) (by omega),offB.mpr g.2.1,←g.2.2.1]
    simp [northJoint,lastN]
  have pen : joint a k R (3+2*m+2)=pair := by
    rw [line _ (by omega) (by omega),←link,offB.mpr g.2.1]
    simp [northJoint,pair,show 3+2*m+2≠t by omega]
  have rest (z) (l : 1≤z) (v : z≤3+2*m+1) : joint a k R z=first := by
    rw [low z l (by omega)]
    simp [northJoint,first,show z≠i by omega,show z≠t by omega]
  rw [header,b,last,pen,rest _ (by omega) (by omega),ite_eq_right (by omega)]
  split <;> exact close108 m (fun j d u=>rest j d (by omega))
#print axioms north
end Incline
end
end Current.Wide.Arch.CrestPass
