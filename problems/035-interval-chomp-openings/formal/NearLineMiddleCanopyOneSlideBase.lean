import NearLineMiddleCanopyOneSlide
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

theorem Slide.finalB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Slide a c l P)
    : won a c (cut a c P (2*a-1)) := by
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
    have := f.bound _ q.1.1;omega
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


theorem Slide.earlyC (s : Size a c) (ll : LowLaw a c) (f : Slide a c l P)
    (b : 2*a<z) (v : z<2*a+(c-3)) (p : P z) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  let Q := cut a c P z
  have m : U a Q (c-3)=c-3 := by
    unfold U; rw [popfull (fun z b u=>survives (f.get b (by omega) (by omega))
      (by omega) (by omega))];omega
  have n : T a Q (c-3)+1=T a P (c-3) := dPop (by omega) (by omega) v p
  have t : T a P (c-3)+1=2*a+(c-3)-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega) (fun _ l r=>f.atC l r)
  have j : Q (2*a-1) := survives (f.get (by omega) (by omega) (by omega)) (by omega) (by omega)
  have h := Pen.singleton s (t:=c-3) (by omega) j
    (fun z b v q => by have := (f.row (by omega) (by omega)).mp q.1;omega)
  have g : goodAt a c off Q (c-3) :=
    (ll Q (f.toFrame.keep (by omega)) _ (by omega)).mpr
      ⟨by omega,by omega,.inr ⟨survives ((f.atC (by omega) (by omega)).mpr (by omega))
        (by omega) (by omega),by omega,h,j⟩⟩
  exact done g.1 g.2


theorem Slide.first (s : Size a c) (f : Slide a c 1 P) : won a c (cut a c P (2*a)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a) (2*a+2)
  have m : above a Q=above a P := popEq (fun z b u=>duoSame (by omega) (by omega) (by omega) (by omega))
  have n : T a Q a+2=T a P a := duoCount ((f.front 0 (by omega)).mpr (by omega))
    ((f.front 2 (by omega)).mpr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s;have := f.ec s
  have r : Rows a c Q :=
    ⟨duoFrame f.toFrame (by omega) (by omega),fun z p=>by have :=f.bound _ p.1.1;omega,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.get (by omega) (by omega) (by omega)),
      fun p=>p.1.2 (.inl rfl)⟩
  apply done (survives ((f.front 2 (by omega)).mpr (by omega)) (by omega) (by omega))
  apply (Table.double s r).mpr
  apply Two.oddMin (by change above a Q%2=0;omega) (by change T a Q a%2=0;omega) _
    (show 3%2=1 from rfl)
  refine ⟨⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((f.front _ (by omega)).mpr (by omega))⟩,?_⟩
  intro i p
  apply Nat.le_of_not_gt;intro h
  have := ((duoBefore (by omega) (by omega)).mp p.2)
  have := (f.front i (by omega)).mp this.1;omega

end
end NearPass.Index.Single
