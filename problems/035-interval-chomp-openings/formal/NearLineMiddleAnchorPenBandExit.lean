import NearLineMiddleAnchorPenBandB
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem pureLeft (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Frame a c P) (v : ∀ z, P z → z<2*a) (b : above a P%2=0)
    (low : ∀ z, a≤z → z<a+(c-2) → (P z ↔ z≠a ∧ z≠a+(c-3)))
    (high : ∀ z, a+k a c≤z → z<2*a → (P z ↔ z≠2*a-2)) :
    Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply (hh.pure f v).mpr
  refine ⟨b,Hall.classify s ll hl f ?_ ?_⟩
  · rintro i l ⟨e,r,⟨_,m,m',_⟩|⟨p,_⟩⟩
    · by_cases d : i=c-2
      · subst i;unfold U at e
        rw [Gap.add _ (j:=a+1) (by omega) (by omega),
          pop0 (r:=a+1) (by intro z b v p;have := (low _ b (by omega)).mp p;omega),
          Gap.add _ (l:=a+1) (j:=a+(c-3)) (by omega) (by omega),
          popfull (l:=a+1) (fun z b v => (low _ (by omega) (by omega)).mpr (by omega)),
          pop0 (l:=a+(c-3)) (by intro z b v p;have := (low _ (by omega) v).mp p;omega)] at e
        omega
      have n : U a P i+1=a+i-a := Spine.missingCount (i:=a) (by omega) (by omega)
        (by intro z b v;rw [low z b (by omega)];omega)
      have u : H a c P i+1=2*a-(a+k a c+i) := Spine.missingCount (i:=2*a-2) (by omega)
        (by omega) (fun z b v=>high z (by omega) v)
      omega
    have := v _ p;omega
  intro i l g
  have t : 0<i := by
    by_cases d : 0<i
    · exact d
    have := g.farOdd;rw [pop0 (by intros;omega)] at this;omega
  obtain ⟨_,_,_,o,n,_⟩ := g.minOdd
  have := n 0 t ((high _ (by omega) (by omega)).mpr (by omega))
  omega

theorem Shell.boundary (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Shell a c l P) :
    won a c (cut a c P (a+(c-3))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have p := f.get (z:=a) (by omega) (by omega) (by omega)
  have q := f.get (z:=a+(c-3)) (by omega) (by omega) (by omega)
  have g : above a (duo a c P (a+(c-3)) a)+2=above a P :=
    duoCount q p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  apply done (survives p (by omega) (by omega))
  change Loss a c off (duo a c P (a+(c-3)) a)
  refine pureLeft s ll hl hh (duoFrame f.toFrame (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · intro z p;have := f.bound _ p.1.1;have := p.2;have := p.1.2; unfold D at *;omega
  · intro z b v;rw [duoBefore (by omega) (by omega),f.row b (by omega)];omega
  intro z b v;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact f.row (by omega) v

theorem Shell.high (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Shell a c l P) (d : c-2≤y) (w : y≤a-3) :
    won a c (cut a c P (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  by_cases e : y=a-3 ∨ (l=c-5 ∧ k a c+3≤y)
  · obtain ⟨x,m⟩ : ∃ x, x=c-1 ∧ P (2*a+(c-3)) ∨ x=c-2 ∧ ¬P (2*a+(c-3)) := by
      by_cases p : P (2*a+(c-3))
      · exact ⟨_,.inl ⟨rfl,p⟩⟩
      exact ⟨_,.inr ⟨rfl,p⟩⟩
    have r : Link a c l x y P := ⟨f,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    apply done (survives (f.get (z:=a+x) (by omega) (by omega) (by omega)) (by omega) (by omega))
    change Loss a c off (duo a c P (a+y) (a+x))
    rw [swapped];exact r.fork s ll hl hh sl tl ol m (by omega)
  by_cases g : l=c-5
  · have r : Link a c l 2 y P := ⟨f,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    apply done (survives (f.get (z:=a+2) (by omega) (by omega) (by omega)) (by omega) (by omega))
    change Loss a c off (duo a c P (a+y) (a+2))
    rw [swapped];exact r.lower s ll hl hh rfl (by omega) (.inr d)
  have r : Link a c l (c-5) y P := ⟨f,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  apply done (survives (f.get (z:=a+(c-5)) (by omega) (by omega) (by omega)) (by omega) (by omega))
  change Loss a c off (duo a c P (a+y) (a+(c-5)))
  rw [swapped];exact r.tiny s ll hl hh sl tl ol (by omega) (by omega) (by omega) (.inr d)


end
end NearPass.Anchor.Pen
