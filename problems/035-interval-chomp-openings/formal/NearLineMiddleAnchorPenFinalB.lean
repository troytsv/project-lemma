import NearLineMiddleAnchorPenCore
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Shell.finalB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Shell a c l P)
    (offD : P (3*a-3) → ∀ z,P z → z<3*a-2) : won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  obtain ⟨x,p,e⟩ : ∃ x, P x ∧ ((x=2*a+(c-4) ∧ ¬P (3*a-3)) ∨ x=3*a-3) := by
    by_cases p : P (3*a-3)
    · exact ⟨_,p,.inr rfl⟩
    exact ⟨_,(f.front (c-4) (by omega)).mpr (by omega),.inl ⟨rfl,p⟩⟩
  have miss : ¬(P (3*a-3) ∧ 3*a-3≠x) := by
    intro h;rcases e with ⟨_,n⟩|n;exact n h.1; exact h.2 n.symm
  apply done (survives p (by omega) (by omega))
  let Q := duo a c P (2*a-1) x
  change Loss a c off Q
  have same : ∀ z, 2*a≤z → z<3*a-2 → (Q z ↔ P z ∧ z≠x) := by
    intro z l u; unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _ => by omega)
  have low : ∀ z, 2*a≤z → z<2*a+(c-4) → (Q z ↔ z≠2*a+l) := by
    intro z b u;rw [same _ b (by omega),f.atC b (by omega)];omega
  apply regular s ll hl tl ol (l:=l) (t:=c-4)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,f.odd,f.low,
    by omega,?_,?_,(low _ (by omega) (by omega)).mpr (by omega),
    fun p => by have := (low _ (by omega) (by omega)).mp p;omega,?_,?_⟩,?_,?_,?_,by omega⟩
  · intro z b v;unfold Q;rw [duoBefore (by omega) (by omega),f.row b v];omega
  · intro z q
    have d := f.bound _ q.1.1
    rcases e with ⟨eq,_⟩|e
    · have := q.2; unfold D at this;omega
    subst x;have := offD p _ q.1.1;omega
  · intro z b v g;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega
  · intro z b v g;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega
  · rw [same _ (by omega) (by omega),show 2*a+k a c+(c-4)=3*a-3 by omega];exact miss
  · have m : pop Q (2*a+(c-4)) (3*a-2)+1=pop P (2*a+(c-4)) (3*a-2) :=
      popDrop (by omega) (by omega) p (fun z b u=>same _ (by omega) u)
    have y := f.tail
    rw [Gap.add P (j:=2*a+(c-3)) (by omega) (by omega),
      popSingle (r:=2*a+(c-3)) (by omega) (by omega)
        ((f.front (c-4) (by omega)).mpr (by omega)) (by intros;omega)] at m
    rw [Gap.add Q (j:=2*a+k a c+(c-4)) (by omega) (by omega),
      pop0 (l:=2*a+k a c+(c-4)) (by
        intro z b u q
        have := (same z (by omega) u).mp q
        rw [show z=3*a-3 by omega] at this;exact miss this)] at m
    omega
  intro j h
  rw [show 2*a+k a c+(c-4)-1=3*a-4 by omega] at h
  rw [same _ (by omega) (by omega),show 2*a+k a c+(c-4)-2=3*a-5 by omega]
  exact ⟨f.top j.1.1 h.1.1,by omega⟩


end
end NearPass.Anchor.Pen
