module

public import Proof.Extra

@[expose] public section

namespace Thin.Plus
open Site

variable {r a k w : Nat} {A C : Trace Site}

/-- The whole old strip already has width 4r+3. When the new row
    has even columns, its leftmost joint takes the two-site detour. -/
theorem append_row (hr : 3≤r) (ha : a<2) (hk : 1≤k)
    (F : Strip r a 0 (4*r+3) k A) (N : NextRail r a k A) :
    ∃ C, Strip r a 0 (4*r+3) (k+1) C ∧ Retain r a k A C ∧ Tail r a (k+1) C := by
  obtain ⟨C,D⟩ := raw hr ha (by omega) hk F N
  by_cases h : (a+(k+1))%2=0
  · have unused : ¬ C.Has (mark (k+1) (4*r+2)) := by rw [D.marks]; omega
    obtain ⟨B,S⟩ := Trace.detour D.large (D.joint h) unused D.free (by simp)
    refine ⟨B,⟨?_,?_,?_⟩,?_,?_⟩
    · intro z h
      rcases (S.mem _).1 h with i|rfl|rfl
      · exact D.inside i
      · simp only [Fits]; omega
      simp only [Fits]; omega
    · intro i x hi _ hx par
      rw [S.mem,D.marks]
      by_cases v : i=k+1 ∧ x=4*r+2
      · exact .inr (.inl (by rw [v.1,v.2]))
      exact .inl (by omega)
    · apply S.legal near_symm D.legal <;> simp [Near,Reach] <;> omega
    · intro i x l y edge away
      have q := F.inside edge.right
      simp only [Fits] at q
      apply S.keep (D.keep edge away)
      rintro (⟨_,e⟩|⟨e,_⟩)
      · have := (aux.inj e).1; omega
      cases e
    apply D.tail.copy
    intro x y e
    apply S.keep e
    rintro (⟨t,_⟩|⟨t,_⟩)
    · have := (mark.inj t).1; omega
    cases t
  refine ⟨C,⟨D.inside,?_,D.legal⟩,D.keep,D.tail⟩
  intro i x hi _ hx par
  rw [D.marks]
  omega

/-- The first joint differs. A retained edge of the second half
    of the original roof enters layer 0 at column 3r+2. -/
theorem roof_edge (hr : 3≤r) :
    ∃ A, Strip r 1 0 (4*r+2) 1 A ∧ NextRail r 1 1 A ∧
      Rail A r 0 0 (2*r+1) ∧ A.Edge (mark 1 (2*r+2)) (aux 0 (3*r+2)) := by
  have X := half_roof hr (a:=1) (by decide) 0
  have Y := half_roof hr (a:=1) (by decide) (2*r+1)
  have U : Strip r 1 0 (2*r+1) 1 (half r 1 0).list := by
    simpa only [Nat.zero_add] using X.strip
  obtain ⟨C,S⟩ := Trace.switch (by rw [X.size]; omega) (by rw [Y.size]; omega)
    (U.disjoint Y.strip) X.endPort Y.startPort
  refine ⟨C,?_,?_,?_,?_⟩
  · rw [← show 2*r+1+2*r+1=4*r+2 by omega]
    exact U.merge Y.strip (by omega) (by omega) S
      (by simp only [Near,top,Reach]; omega) (by simp only [Near,top,Reach]; omega)
  · intro s hs par
    rw [show s=0 by omega]
    have l : C.Link (top 1 0) (aux 0 (0+r)) (top 1 (0+2*r)) :=
      ⟨S.left X.rim.1 (otherAux (by omega)),
        S.left X.rim.2.1 (otherAux (by omega)),X.rim.2.2⟩
    unfold top at l
    rw [show (1+(0+2*r))%2=1 by omega] at l
    exact l
  · have l : C.Link (top 1 (2*r+1)) (aux 0 (2*r+1+r)) (top 1 (2*r+1+2*r)) :=
      ⟨S.right Y.rim.1 (otherAux (by omega)),
        S.right Y.rim.2.1 (otherAux (by omega)),Y.rim.2.2⟩
    unfold top at l
    rw [show (1+(2*r+1))%2=0 by omega,show (1+(2*r+1+2*r))%2=0 by omega] at l
    exact l
  have g := (half r 1 (2*r+1)).next (i:=0) (j:=1) (show 0<2*r+1 by omega)
    (show 1<2*r+1 by omega) (.inl rfl)
  change (half r 1 (2*r+1)).list.Edge (top 1 (2*r+1+1)) (aux 0 (2*r+1+jumpBack r 0)) at g
  unfold top at g
  rw [show (1+(2*r+1+1))%2=1 by omega,show 2*r+1+1=2*r+2 by omega,
      show 2*r+1+jumpBack r 0=3*r+2 by unfold jumpBack; split <;> omega] at g
  exact S.right g (otherAux (by omega))

theorem first_rows (hr : 3≤r) :
    ∃ C, Strip r 1 0 (4*r+3) 2 C ∧ NextRail r 1 2 C ∧ Rail C r 0 0 (2*r+1) ∧
      C.Edge (mark 1 (4*r+2)) (aux 1 (3*r+2)) := by
  obtain ⟨A,F,N,T,J⟩ := roof_edge hr
  obtain ⟨C,D⟩ := raw hr (by decide) (by omega) (by decide) F N
  have g := D.keep J (.inr (.inl (by omega)))
  have unused : ¬ C.Has (mark 1 (4*r+2)) := by rw [D.marks]; omega
  obtain ⟨B,S⟩ := Trace.detour D.large g unused D.free (by simp)
  have bottom : Tail r 1 2 B := by
    apply D.tail.copy
    intro x y e
    apply S.keep e
    rintro (⟨t,_⟩|⟨t,_⟩) <;> cases t
  refine ⟨B,⟨?_,?_,?_⟩,bottom.ready,?_,S.middle⟩
  · intro z h
    rcases (S.mem _).1 h with i|rfl|rfl
    · exact D.inside i
    · simp only [Fits]; omega
    simp only [Fits]; omega
  · intro i x hi _ hx par
    rw [S.mem,D.marks]
    by_cases v : i=1 ∧ x=4*r+2
    · exact .inr (.inl (by rw [v.1,v.2]))
    exact .inl (by omega)
  · apply S.legal near_symm D.legal <;> simp [Near,Reach] <;> omega
  have save {x} (e : A.Edge (mark 0 x) (aux 0 (2*r+1+r))) :=
    S.keep (D.keep e (.inr (.inr (by omega)))) (otherAux (by omega))
  exact ⟨save T.1, save T.2.1,T.2.2⟩

end Thin.Plus
