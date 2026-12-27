import EdgeFifthContrast
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def wall (a c k j y : Nat) (P : Board) := Interval.duo a c P (2*a+(k+j)) (2*a+(k+y))

theorem Line.tail (s : Bounds a c k m) (p : Line a c k m u P) (l : u<j) (h : j<m) :
    ¬goodAt a c off P (2*a+(k+j)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high;have :=s.e;have :=s.odd
  obtain ⟨r,eq⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  let R := fun y=>wall a c k j y P
  let g := fun y=>joint a k (R y)
  have gd (y) (e : 1≤y) (t : y≤2) (z) (v : z<a) : R y (2*a+z) ↔ z≠k+j ∧ z≠k+y := by
    simp only [R,wall,Interval.duo,cut,D,p.f.haveAt (2*a+z) (by omega) (by omega),true_and]
    omega
  have gq (y) (e : 1≤y) (t : y≤2) (z) (_v : z<a) : R y (3*a+z) ↔ P (3*a+z) ∧ z<k+y := by
    constructor
    · intro h;exact ⟨h.1.1,by have :=h.2;unfold D at this;omega⟩
    exact fun v=>⟨⟨v.1,by unfold D;omega⟩,by unfold D;omega⟩
  have out (y) (e : 1≤y) (t : y≤2)
      (read : CrestRead.inside (g y) right b (header b (g y) 7)=1) :
      ¬goodAt a c off P (2*a+(k+j)) := by
    apply Answer.reject (y:=2*a+(k+y))
    refine p.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
    refine (lowerBoard s.toSize (CrestWord.certify eq len)
      ((p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega))
      ?_).mp (calculate.mpr ?_)
    · intro z h
      rcases p.stop z h.1.1 with v|rfl
      · exact v
      exact False.elim (h.2 (by unfold D;omega))
    have tp : Profile.tip a (R y)=right := by
      simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
      exact ⟨(gd y e t 0 (by omega)).mpr (by omega),(gq y e t 0 (by omega)).mpr ⟨p.q0,by omega⟩,
        fun h=>h.1.2 (by unfold D;omega)⟩
    change CrestRead.inside (g y) (Profile.tip a (R y)) b
      (header b (g y) (outside m (Profile.slot a (R y)) r 3))=1
    have slots : outside m (Profile.slot a (R y)) r 3=7 := by
      apply fullRun _ (.inl rfl)
      intro z l r
      simp only [Profile.slot,Profile.both,Slot.mk.injEq,onB]
      rw [gq y e t _ (by omega),gd y e t _ (by omega)]
      exact ⟨⟨p.center _ (by omega) (by omega),by omega⟩,by omega⟩
    rwa [tp,slots]
  have read (y) (e : 1≤y) (t : y≤2) (z) (n : 1≤z) (v : z≤m) :
      g y z=⟨ink P (3*a+z),true,decide (z<y),decide (z≠j ∧ z≠y)⟩ := by
    simp only [g,joint,Joint.mk.injEq,onB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,(gd y e t _ (by omega)).mpr (by omega),
      Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
    · rw [onB,onB,gq y e t _ (by omega),and_iff_left (by omega : z<k+y)]
    · rw [onB,decide_eq_true_eq,gq y e t _ (by omega)]
      exact ⟨fun v=>by have :=v.2;omega,fun h=>⟨p.center _ (by omega) (by omega),by omega⟩⟩
    rw [onB,decide_eq_true_eq,gd y e t _ (by omega)];omega
  have a1:=read 1 (by omega) (by omega)
  have a2:=read 2 (by omega) (by omega)
  have mid (z) (e : 3≤z) (d : z≤m) : g 1 z=g 2 z ∧
      g 1 z=⟨ink P (3*a+z),true,false,decide (z≠j)⟩ := by
    rw [a1 _ (by omega) d,a2 _ (by omega) d]
    simp [show ¬z<1 by omega,show ¬z<2 by omega,show z≠1 by omega,show z≠2 by omega]
  have n:=mid j (by omega) (by omega)
  have ex : g 1 j=notch := by
    rw [n.2,onB.mpr (p.center _ (by omega) (by omega))];simp [notch]
  refine Or.elim (twin b (by omega) (by omega) ex (n.1.symm.trans ex) ?_ ?_)
    (out 1 (by omega) (by omega)) (out 2 (by omega) (by omega))
  · refine ⟨?_,?_,?_,?_,?_⟩
    · rw [a1 _ (by omega) (by omega),offB.mpr p.q1];simp [lastN]
    · rw [a1 _ (by omega) (by omega),onB.mpr p.q2];simp [first,show 2≠j by omega]
    · rw [a2 _ (by omega) (by omega),offB.mpr p.q1];simp [behindH,show 1≠j by omega]
    · rw [a2 _ (by omega) (by omega),onB.mpr p.q2];simp [notch]
    intro i e d
    have b:=mid i e (by omega)
    refine ⟨b.1,?_⟩
    rw [b.2,decide_eq_true (by omega : i≠j)]
    cases ink P (3*a+i) <;> decide
  intro i e d
  have b:=mid i (by omega) (by omega)
  rw [←b.1,b.2,onB.mpr (p.center _ (by omega) (by omega)),decide_eq_true (by omega : i≠j)]
  exact ⟨rfl,rfl⟩
#print axioms Line.tail
end
end Screen.DuoPass.EdgeFifth.Solo
