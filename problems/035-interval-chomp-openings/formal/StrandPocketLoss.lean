import StrandPocket

namespace Interval.Strand
noncomputable section
variable {a c x y : Nat} {P : Board}

theorem Pocket.regular (s : Size a c) (g : Pocket a c P) (px : P x) (l : 3≤x) (r : x<c-2) :
    ∃ y, cut a c P x y ∧ (Pocket a c (duo a c P x y) ∨ Loss a c (mark a) (duo a c P x y)) := by
  have := s.line;have := s.bound
  have n : x=3 ∨ P 3 ∧ 3≠x ∨ ∀ z, a+3≤z → z<a+c-2 → P z → False := by
    by_cases t : x=3
    · exact .inl t
    exact .inr (g.link.imp_left fun p => ⟨p,Ne.symm t⟩)
  by_cases h : ∃ y, 3≤y ∧ y<c-2 ∧ P y ∧ x≠y
  · have h' : ∃ y, 3≤y ∧ y<c-2 ∧ P y ∧ x≠y ∧
        (x=3 ∨ y=3 ∨ ∀ z, a+3≤z → z<a+c-2 → P z → False) := by
      obtain ⟨y,u,v,p,d⟩ := h
      rcases n with f|⟨b,e⟩|e
      · exact ⟨y,u,v,p,d,.inl f⟩
      · exact ⟨3,by omega,by omega,b,Ne.symm e,.inr (.inl rfl)⟩
      exact ⟨y,u,v,p,d,.inr (.inr e)⟩
    obtain ⟨y,u,v,py,d,e⟩ := h'
    have none : ∀ z, a+3≤z → z<a+c-2 → ¬duo a c P x y z := by
      intro z w q f
      obtain ⟨b,m⟩ := (duo_eq ..).mp f
      unfold Gone D at m
      rcases e with e|e|e
      · omega
      · omega
      exact e z w q b
    refine ⟨y,⟨py,by unfold D;omega⟩,.inl ⟨?_,fun _ h => g.loc _ h.1.1,
      .inr none,?_,by rw [pop0 none]⟩⟩
    · intro z k
      rw [duo_eq];refine ⟨g.pins _ k,?_⟩;unfold must at k;unfold Gone D;omega
    have := dropTwo (a:=a) (c:=c) l r u v px py d (by omega)
    have := g.odd;omega
  refine ⟨a+2,⟨g.pins _ (by unfold must;omega),by unfold D;omega⟩,.inr ?_⟩
  have e : duo a c P x (a+2) = pos 15 (Center.site a c) 7199 := by
    funext z;apply propext
    rw [mask15_7199 s,duo_eq]
    constructor
    · rintro ⟨q,m⟩
      unfold Gone D at m
      rcases g.loc _ q with b|⟨i,j⟩|⟨i,j⟩
      · unfold must at b;omega
      · exact (h ⟨z,i,j,q,by omega⟩).elim
      rcases n with f|⟨u,v⟩|u
      · omega
      · exact (h ⟨3,by omega,by omega,u,Ne.symm v⟩).elim
      exact (u z i j q).elim
    intro u;unfold Gone D;exact ⟨g.pins _ (by unfold must;omega),by omega⟩
  rw [e]
  exact (Center.action s).done check15 (by decide)

theorem Pocket.loss (s : Size a c) (v : Pocket a c P) : Loss a c (mark a) P := by
  have := s.line;have := s.bound
  refine sustained P (Pocket a c) _ (2*a) ?_ v
  intro Q g
  have m := g.pins
  have t : Q (a-1) := m _ (by unfold must;omega)
  have b : Q a := m _ (by unfold must;omega)
  have j : Q (a+2) := m _ (by unfold must;omega)
  refine ⟨fun z p => by have :=g.loc _ p;unfold must at this;omega,?_,?_⟩
  · rintro (⟨h,_⟩|⟨_,⟨f,_⟩|⟨_,f,_⟩⟩)
    · exact h (m _ (by unfold must;omega))
    · exact f t
    exact f (iff_of_true t b)
  intro x p
  have sh := g.loc _ p
  unfold must at sh
  by_cases k : x=0
  · subst x;exact .inl (quitZero s t)
  by_cases u : x=1 ∨ x=2
  · exact .inr ⟨c-1,⟨m _ (by unfold must;omega),by unfold D;omega⟩,
      .inr ((g.lowReturn (x:=x) s (by omega) (by omega)).loss s)⟩
  by_cases e : 3≤x ∧ x<c-2
  · exact .inr (g.regular s p e.1 e.2)
  right
  by_cases f : c-1≤x ∧ x≤c
  · refine ⟨1,⟨m _ (by unfold must;omega),by unfold D;omega⟩,.inr ?_⟩
    rw [swapped];exact (g.lowReturn s (by omega) f).loss s
  by_cases r : x=a-1
  · subst x;exact ⟨a+2,⟨j,by unfold D;omega⟩,.inr ((g.bareReturn s (by omega) (by omega) j).loss s)⟩
  by_cases d : x=a
  · subst x;exact ⟨2*a-1,⟨m _ (by unfold must;omega),by unfold D;omega⟩,.inr ((g.sideReturn s).loss s)⟩
  by_cases q : x=2*a-1
  · subst x;refine ⟨a,⟨b,by unfold D;omega⟩,.inr ?_⟩
    rw [swapped];exact (g.sideReturn s).loss s
  refine ⟨a-1,⟨t,by unfold D;omega⟩,.inr ?_⟩
  rw [swapped];exact (g.bareReturn s (by omega) (by omega) p).loss s
#print axioms Pocket.loss
end
end Interval.Strand
