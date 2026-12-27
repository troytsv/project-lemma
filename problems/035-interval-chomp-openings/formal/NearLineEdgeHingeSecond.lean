import NearLineEdgeHingeRet
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem Second.highMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Second a c y r b P)
    (l : a+(c-2)≤j) (u : j<2*a) (p : P j) :
    Hall.Answer a c (Family a c) (cut a c P j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have := f.stock.stop; have := f.limit; have := f.stock.odd
  by_cases t : j=2*a-1
  · subst j
    by_cases w : P (3*a-1)
    · have q := f.stock.high (a+2*(c-1)) (by omega) (by omega)
      have g := separated s ll hl hh (f.toSep s w (by omega) (by omega) q)
      rw [swapped] at g
      exact .inl (Hall.done (survives q (by omega) (by omega)) g)
    have q := (f.lowC (r-1) (by omega)).mpr (by omega)
    exact .inl (Hall.done (survives q (by omega) (by omega)) (Pen.ret s ll hl tl ol (f.leave s w)))
  by_cases h : j=a+(c-2)
  · exact f.mate s l (by omega) p (by intros;omega)
  by_cases d : ∀ z,3*a≤z → P z → D a c j z
  · obtain ⟨i,li,ui,q,n⟩ : ∃ i,y<i ∧ i<c-2 ∧ P (a+i) ∧
        (a+i=a+(c-3) ∨ (∀ z,2*a+k a c≤z → z<3*a → P z → D a c j z)) := by
      by_cases e : P (a+(c-3))
      · exact ⟨_,by omega,by omega,e,.inl rfl⟩
      refine ⟨_,f.limit,by omega,f.stock.edge,.inr ?_⟩
      intro z l r t
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
      have :=f.highC _ (by omega) t _ (by omega) e
      unfold D;omega
    have g :=anchor s ll hl hh (f.toCore s (x:=y) (by omega) (by omega) q p
      (.inr ⟨n,by omega,by omega,d⟩) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (.inr f.gap))
    rw [swapped] at g
    exact .inl (Hall.done (survives q (by omega) (by omega)) g)
  apply f.mate s l _ p
  · intro e
    by_cases h : j≤a+(c-1)+(y-2)
    · exact h
    apply False.elim;apply d
    intro z k p
    have := f.roof _ p
    have ne : z≠3*a+(y-1) := fun t=>(f.tail e).2 (t ▸ p)
    unfold D;omega
  by_cases v : j<a+2*(c-1)
  · exact v
  exact False.elim (d (by intro z k p;have :=f.roof _ p;unfold D;omega))

theorem Second.answer (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Second a c y r b P)
    (l : a≤z) (p : P z) : Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  by_cases i : z<a+(c-2)
  · exact f.lowMove s ll hl hh ol l i p
  by_cases b : z<2*a
  · exact f.highMove s ll hl hh tl ol (by omega) b p
  by_cases j : z=2*a
  · subst z; exact .inl (f.cZero s ll hl)
  by_cases e : z<2*a+k a c
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC t (by omega)).mp p
    exact .inl (f.lowPos s ll (by omega) (by omega) p)
  by_cases t : z<3*a+min r (y-2)
  · exact f.outer s (by omega) t p
  have := f.roof z p
  have d : r=y := by omega
  have ne : z≠3*a+(y-1) := fun v => (f.tail d).2 (v ▸ p)
  exact f.special s d (.inr (by omega))

#print axioms Second.answer
end
end NearPass.Hinge.Parcel
