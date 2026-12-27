import EdgeEndsFourA
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem Four.high (s : Size a c) (v : Four a c P) (l : a+c+2≤x) (r : x<2*a+1)
    (p : P x) : Return a c (Four a c) (cut a c P x) := by
  have := s.width; have := s.offset
  have step : ∃ y, a+c+2≤y ∧ y<2*a+2 ∧ P y ∧ y≠x ∧ (x<2*a+6-c ↔ y<2*a+6-c) ∧
      (y=2*a+1 → ∀ z, 2*a+6-c≤z → z<2*a+1 → P z → z=x) := by
    by_cases i : x<2*a+6-c
    · obtain ⟨y,j,k,q,n⟩ := popOther l i p v.lower
      exact ⟨y,j,by omega,q,n,by omega,by omega⟩
    by_cases ex : ∃ y, 2*a+6-c≤y ∧ y<2*a+1 ∧ P y ∧ y≠x
    · obtain ⟨y,j,k,q,n⟩ := ex
      exact ⟨y,by omega,by omega,q,n,by omega,by omega⟩
    exact ⟨_,by omega,by omega,v.top x (by omega) p,by omega,by omega,fun _ z j k q =>
      Classical.byContradiction fun n => ex ⟨z,j,k,q,n⟩⟩
  obtain ⟨y,i,j,q,e,low,t⟩ := step
  have d : ¬D a c x y := by unfold D; omega
  have g := cnt (l:=a+c+2) (r:=2*a+2) (by omega) (by omega) p q d
  have b := cnt (l:=a+c+2) (r:=2*a+6-c) (by omega) (by omega) p q d
  have b' := v.lower; have g' := v.even; have h := v.h; have z := v.z
  have h' := (sameHeads (x:=x) (y:=y) (P:=P) s (by omega) (by omega) (by omega) (by omega)).1
  have z' := cntZ (by omega) (by omega) p q d
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at g
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at z'
  refine reply q d ⟨⟨(v.toRack.high s (by omega)).high s (by omega),by omega⟩,
    (v.al.high s (by omega)).high s (by omega),by omega,
    preserveMin s (preserveMin s v.mn (by omega) (by omega)) (by omega) (by omega),by omega,?_,?_⟩
  · split at b <;> split at b <;> omega
  intro j' l' p'
  rw [duo_eq] at p' ⊢
  refine ⟨v.top j' l' p'.1,?_⟩
  have h := v.zone _ p'.1
  have d' := p'.2
  unfold Gone D at d' ⊢; unfold plain at h
  by_cases ey : y=2*a+1
  · have := t ey j' l' (by omega) p'.1; omega
  omega

theorem fourGood (s : Size a c) (w : Strips a c) (v : Four a c P) : Good a c P := by
  have := s.width; have := s.offset
  refine strategy (Four a c) ?_ (v.zone.sz s) v
  intro Q u
  have h := u.h; have z := u.z; have t := u.mn.toe0
  refine ⟨safeN s u.toFloor u.n,?_⟩
  intro x p
  by_cases safe : mark a c (cut a c Q x)
  · exact .inl safe
  have l := restrictX s u.toFloor u.n p safe
  have i := u.zone x p; unfold plain at i
  by_cases r : x<c+1
  · exact u.attack s w l r p safe
  by_cases j : x<a+4-2*c
  · exact u.toRack.oPair s w (by omega) (.inr ⟨.inr h,z,t⟩) ⟨by omega,j⟩ p
  by_cases k : x<a
  · exact False.elim (safe (.inl (qLock s u.toFloor (by omega) k (.inr h))))
  have al := u.al.high (x:=x) s (by omega)
  by_cases ne : x<a+2
  · have e := lessEdge s ⟨by omega,ne⟩ p
    have z' : Z a c (cut a c Q x)=Z a c Q := cPop (by omega) (by omega)
    exact (u.toRack.high s (x:=x) (by omega)).seven s w (by omega) (by omega)
      (by rw [sameToe s (by omega) (by omega)]; exact t) (by omega) (al.nonzero s)
  by_cases zz : x<a+c+1
  · have e := sameEdge (P:=Q) (x:=x) s (by omega) (by unfold rim; omega)
    have z' : Z a c (cut a c Q x)+1=Z a c Q := dPop (by omega) (by omega) zz p
    have j : a+2≠x := by intro eq; subst x; unfold toe at t; rw [bit1 p] at t; omega
    exact fixFirst s w (u.toPack.step s (by omega) (by omega) (by omega)) (by omega)
      (by rw [sameToe s (by omega) j]; exact t) (by omega) al
  by_cases y : x=2*a+1
  · subst x; exact solved (u.al 5 (by omega)) (by unfold D; omega) (u.apex s w p)
  exact u.high s (by omega) (by omega) p

#print axioms fourGood
end
end EdgeEnds
