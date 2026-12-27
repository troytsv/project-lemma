import NearLineMiddlePassLowCut
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x i b v : Nat} {P : Board}


theorem uniqueLast (s : Size a c) (_u : x<c-1) (k' : P (2*a-1))
    (v : H a c P x=1) : onlyLast a c x P := by
  have := s.width;have := s.offset
  unfold H k at v
  intro z l r p
  unfold k at l
  by_cases e : z=2*a-1
  · exact e
  have h := monoPop (l:=a+(a+1-c)+x) P (show z+1≤2*a-1 by omega)
  rw [pop,ite_eq_left l,bit1 p] at h
  have g : a+(a+1-c)+x≤2*a-1 := by omega
  have f : pop P (a+(a+1-c)+x) (2*a-1+1)=1 := by
    rw [show 2*a-1+1=2*a by omega,v]
  rw [pop,ite_eq_left g,bit1 k'] at f
  omega

theorem lowLaw (s : Size a c) : LowLaw a c := by
  intro P h x u
  by_cases e : T a P x=0
  · exact noUpper s h u e
  have := s.width;have := s.offset
  have n := fullCount s h u
  obtain ⟨v,x₀⟩ := forcedB s h u e
  have v' : cut a c P x a := (survivesB s u (by omega) (by omega)).mpr v
  have l : a+k a c+x≤2*a-1 := by unfold k;omega
  obtain ⟨j,r⟩ := countBC s u P
  constructor
  · intro w
    have b := forced s h u e w
    have m : Quiet a c (cut a c P x) := by
      apply Classical.byContradiction
      intro no
      obtain ⟨z,p,t⟩ := towerExit s (towerFrame s h u b) (.inl v') no
      exact (recursion.mp w.2).2 ⟨_,p,towerWin s ((towerFrame s h u b).down z) t⟩
    rcases m with q|⟨g,_,d,y,t⟩
    · have := q.2.1;omega
    have f : H a c P x=1 := popSingle l (by omega) g.1 b
    have w' : cut a c P x (2*a) := by
      rcases digit (cut a c P x) (2*a) with w|w
      · exact w.2
      have := w.1; omega
    exact ⟨by omega,by omega,.inr ⟨w'.1,by omega,f,g.1⟩⟩
  rintro ⟨t,_,⟨m,_⟩|⟨k,y,b,g⟩⟩
  · exact False.elim (e m)
  have q := towerFrame s h u (uniqueLast s u g b)
  have v₀ := bit1 ((survivesC s u (by omega : 2*a≤2*a) (by omega)).mpr k)
  exact ⟨h.base _ (by omega) (.inl (by omega)),towerWin s q
    (.inr ⟨(survivesH s u l (by omega)).mpr g,v',by omega,by omega,by omega⟩)⟩

#print axioms lowLaw

end
end NearPass
