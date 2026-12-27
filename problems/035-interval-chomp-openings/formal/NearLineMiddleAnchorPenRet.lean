import NearLineMiddleAnchorPenMate
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem clearToEven (s : Size a c) (tl : TwoRowsLaw a c) (f : Frame a c P)
    (p : P a) (q : P (2*a)) (roof : ∀ z,P z → z<3*a)
    (n : above a P%2=0) (e : L a c P%2=1) (g : F a c P%2=0)
    (d : ∀ i, 0<i → Left a c P i → ∀ j, Right a c P j → i<j) : won a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have o : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
  have m : L a c (cut a c P (2*a))+1=L a c P := dPop (by omega) (by omega) (by omega) q
  have r : F a c (cut a c P (2*a))=F a c P := cPop (by omega) (by omega)
  apply done q
  apply evenSep s tl ⟨f.keep (by omega),fun z t => roof z t.1,survives p (by omega) (by omega),
    fun t => t.2 (.inl rfl)⟩ (by omega) (by omega) (by omega)
  intro i p j q
  have := p.2.2; unfold D at this
  exact d _ (by omega) ⟨p.1,p.2.1⟩ _ ⟨q.1,q.2.1⟩

theorem clearToOdd (s : Size a c) (ol : OriginLaw a c) (f : Frame a c P)
    (p : P a) (q : P (2*a)) (roof : ∀ z,P z → z<3*a)
    (n : above a P%2=0) (l : ¬P (2*a-1)) (g : F a c P%2=1)
    (b : P (a+1)) (u : P (a+2)) (d : ∀ j, Right a c P j → 0<j) : won a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q := cut a c P (a+1)
  have e : above a Q+1=above a P := dPop (by omega) (by omega) (by omega) b
  have y : F a c Q=F a c P := by
    apply fEq s
    intro j
    have w := clip (t:=1) s (by omega) (by omega) b
    rw [show Q=cut a c P (a+1) by rfl,w.right]
    exact ⟨And.left,fun q => ⟨q,d j q⟩⟩
  apply done b
  apply ol.odd (P:=Q) (b:=2) ⟨f.keep (by omega),survives p (by omega) (by omega),
    fun p => l p.1,survives q (by omega) (by omega),fun z p => roof z p.1,
    fun z p d => by have := p.2; unfold D at this; omega⟩ (by omega) (by omega)
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr u,?_⟩ rfl
  intro i j v
  have u := v.1.2; have w := v.2; unfold D at u w; omega

theorem retStop (s : Size a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Frame a c P) (roof : ∀ z, P z → z<3*a) (p : P a) (q : P (2*a))
    (l : ¬P (2*a-1)) (n : above a P%2=0) (e : L a c P%2=1)
    (d : ∀ i, 0<i → Left a c P i → ∀ j, Right a c P j → i<j) : won a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases g : F a c P%2=0
  · exact clearToEven s tl f p q roof n e g d
  by_cases j : ∃ i, 2≤i ∧ Left a c P i
  · obtain ⟨i,h,t⟩ := j
    have := t.1
    exact clearToOdd s ol f p q roof n l (by omega)
      (Hall.forced s f t.2 (by omega) (by omega) (by omega) (by omega))
      (Hall.forced s f t.2 (by omega) (by omega) (by omega) (by omega))
      (fun k r => Nat.lt_trans (by omega) (d i (by omega) t k r))
  apply ol.even ⟨f,p,l,q,roof,?_⟩ n
  intro z r w
  by_cases h : 2*a+k a c≤z
  · exact h
  have x : z=2*a+1 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    by_cases h0 : 2≤i
    · exact False.elim (j ⟨i,h0,by omega,r⟩)
    omega
  subst z
  unfold L at e
  rw [firstBit q (by omega),firstBit r (by omega),pop0 (by
    intro z b v p
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact j ⟨i,by omega,by omega,p⟩)] at e
  omega

theorem ret (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (h : Ret a c b w P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Ret a c b w) _ h
  intro Q f
  refine ⟨fun z p => by have := f.roof z p; omega,f.free s ll hl,?_⟩
  intro z l p
  by_cases e : 2*a<z
  · exact f.cMove s p e
  by_cases j : z=2*a
  · subst z; exact .inl (f.noOrigin s tl)
  by_cases i : z=a
  · subst z; exact .inl (f.atZero s ll)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le l
  have n : above a (cut a c Q (a+y))+1=above a Q := dPop (by omega) l (by omega) p
  have := f.eb
  by_cases g : L a c (cut a c Q (a+y))%2=1
  · exact .inl (retStop s tl ol (f.toFrame.keep l) (fun z q => f.roof z q.1)
      (survives f.zero (by omega) (by omega)) (survives f.origin (by omega) (by omega))
      (fun q => f.last q.1) (by omega) g
      (fun i u p j q => f.strict i u ⟨p.1,p.2.1⟩ j ⟨q.1,q.2.1⟩))
  by_cases b : y≤k a c
  · have := ((clip s (by omega) b p).counts' s).1
    exact f.bPair s p b (by omega) (by omega)
  have m : L a c (cut a c Q (a+y))=L a c Q := cPop (by omega) (by omega)
  have := f.ec s; omega

#print axioms ret

end
end NearPass.Anchor.Pen
