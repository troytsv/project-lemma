import NearLineMiddleAnchorPenTrailAlt
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Regular.endMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Regular a c l t P) :
    Answer a c (UnitTrail a c) (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  by_cases n : t=2 ∨ ∃ i, 0<i ∧ i<l ∧ P (2*a+i)
  · exact .inl (f.endLow s tl n)
  have empty : ∀ i, 0<i → i<l → ¬P (2*a+i) := fun i j u p => n (.inr ⟨i,j,u,p⟩)
  have d : 2<t := by have : t≠2 := fun g => n (.inl g);omega
  by_cases w : WSpan a c t P 1%2=1
  · exact .inl (f.toTrail.endOdd s ol w)
  by_cases e : ∃ x, 0<x ∧ x<t ∧ x%2=0 ∧ WSpan a c t P x%2=0
  · obtain ⟨x,b,u,o,m⟩ := e
    exact .inl (f.toTrail.endEven s ll hl tl ol empty b u o m)
  refine .inr ⟨_,survives (f.toTrail.get s (z:=a+(k a c+(t-1))) (by omega) (by omega))
    (by omega) (by omega),.inr ⟨t-2,f.shift s d empty (by omega) ?_⟩⟩
  intro x j v m;have h : WSpan a c t P x%2≠0 := fun q => e ⟨_,j,v,m,q⟩;omega

theorem regular (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (g : Regular a c l t P) :
    Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine solve (UnitTrail a c) ?_ (.inl ⟨l,t,g⟩)
  intro Q h
  obtain ⟨l,t,f,o⟩ : ∃ l t, Trail a c l t Q ∧ (Regular a c l t Q ∨ Alt a c t Q) := by
    rcases h with ⟨l,t,f⟩|⟨t,f⟩
    · exact ⟨_,_,f.toTrail,.inl f⟩
    exact ⟨_,_,f.toTrail,.inr f⟩
  refine ⟨fun z p => by have := f.roof s _ p;omega,f.free s ll hl,?_⟩
  intro z b p
  by_cases d : 2*a<z
  · rcases o with r|r <;> exact r.cMove s p d
  by_cases e : z=2*a
  · subst z
    apply Or.inl
    apply f.noZero s tl
    rcases o with r|r
    · exact fun p => False.elim (r.empty p)
    exact fun _ => r.head.mp
  by_cases i : z=a
  · subst z;exact .inl (f.zero s ll)
  have := (f.row z b (by omega)).mp p
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le b
  by_cases v : y≤t
  · exact .inl (f.hit s ll hl tl ol (by omega) v)
  by_cases u : y<k a c+t
  · exact .inl (f.highReply s ll hl tl ol (by omega) u)
  rw [show y=k a c+t by omega]
  rcases o with r|r
  · exact r.endMove s ll hl tl ol
  exact .inl (r.end s ol)

#print axioms regular

end
end NearPass.Anchor.Pen
