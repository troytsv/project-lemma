import NearLineMiddleAnchorPenTrailEnd
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Regular.ec (s : Size a c) (f : Regular a c l t P) : T a P a%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have n := f.tail; have m := f.toTrail.ec;unfold T at *
  rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),Gap.add _ (l:=2*a+t) (j:=2*a+k a c+t)
    (by omega) (by omega),pop0 (l:=2*a+k a c+t) (by
      intro z l u p;have := f.bound z p;exact f.empty (by rwa [show 2*a+k a c+t=z by omega]))]
  omega

theorem Regular.endLow (s : Size a c) (tl : TwoRowsLaw a c) (f : Regular a c l t P)
    (d : t=2 ∨ ∃ i, 0<i ∧ i<l ∧ P (2*a+i)) : won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have p := f.toTrail.get s (z:=a+(k a c+t)) (by omega) (by omega)
  let Q := duo a c P (a+(k a c+t)) (2*a)
  have g : Rows a c Q := ⟨duoFrame f.toFrame (by omega) (by omega),fun z p => f.toTrail.roof s _ p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.toTrail.get s (by omega) (by omega)),
    fun p => p.2 (.inl rfl)⟩
  have n : above a Q+1=above a P := popDrop (by omega) (by omega) p
    (fun z l r => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  have m : T a Q a+1=T a P a := popDrop (by omega) (by omega) f.origin (by
    intro z l u; unfold Q;rw [duoEq];apply and_congr_right;intro r
    have := f.bound z r
    have d : z≠2*a+k a c+t := fun e => f.empty (e ▸ r)
    unfold D;omega)
  have := f.toTrail.eb s;have := f.ec s
  apply done (survives f.origin (by omega) (by omega))
  apply (tl g).mpr
  refine .inl ⟨by omega,by omega,?_⟩
  intro b h e
  have pos : 0<b := by have := h.mem.2.2;unfold D at this;omega
  rcases d with d|⟨i,l',u,p⟩
  · have no : ∀ j, Right a c Q j → 0<j → False := by
      intro j q l
      have := q.2.1.2; have := q.1;unfold D at *
      exact f.start d (by rw [show j=1 by omega] at q;exact q.2.1.1)
    refine ⟨fun j p _ _ u => ?_,fun w => no b w.2.2 pos⟩
    obtain ⟨k,r,b⟩ := vPoint s (show V a c Q j≠0 by omega)
    exact no k r (by omega)
  have m := h.least i ⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p⟩
  have t' := f.pre (2*a+b-1) (by omega) (by omega) (by omega)
  rw [show 2*a+b-1+1=2*a+b by omega] at t'
  have q := t'.mpr h.mem.2.1.1
  have := h.least (b-1) ⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (by rwa [show 2*a+(b-1)=2*a+b-1 by omega])⟩
  omega

theorem Alt.end (s : Size a c) (ol : OriginLaw a c) (f : Alt a c t P) :
    won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  apply f.toTrail.endOdd s ol
  have n := f.upper.even (by omega)
  unfold WSpan; rw [firstBit f.near (by omega),Nat.add_assoc,show 1+1=2 by rfl]
  omega

end
end NearPass.Anchor.Pen
