import NearLineMiddleAnchorGapOutlet
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Post (a c r y : Nat) (P : Board) extends Frame a c P where
  mode : y=a-4 ∨ y=a-3
  cols : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-2) ∧ z≠a+y ∧ z≠2*a-2)
  eb : above a P%2=0
  ec : T a P a%2=0
  zero : P (2*a)
  one : ¬P (2*a+1)
  two : P (2*a+2)
  roof : ∀ z,P z → z<2*a+(c-4)
  front : Domino (duo a c P (2*a-1) (2*a+2)) (2*a+1) (2*a+k a c)

theorem Post.low (s : Size a c) (f : Post a c r y P) (v : i<c-2) : P (a+i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.mode;have := f.eb;have := f.ec
  exact (f.cols _ (by omega) (by omega)).mpr (by omega)

theorem Post.prefixB (s : Size a c) (f : Post a c r y P) (v : i≤c-2) : U a P i=i := by
  unfold U;rw [popfull (by
    intro z l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.low s (by omega))];omega

theorem Post.last (s : Size a c) (f : Post a c r y P) : P (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.mode;have := f.eb;have := f.ec
  exact (f.cols _ (by omega) (by omega)).mpr (by omega)

theorem Post.count (s : Size a c) (f : Post a c r y P) : H a c P 2=c-5 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.mode;have := f.eb;have := f.ec
  have q : pop P (a+k a c+2) (2*a-2)+1=2*a-2-(a+k a c+2) :=
    Spine.missingCount (i:=a+y) (by omega) (by omega) (by
      intro z b u;rw [f.cols _ (by omega) (by omega)];omega)
  unfold H; rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),
      popSingle (l:=2*a-2) (by omega) (by omega) (f.last s)
        (by intro z b u p;have := (f.cols _ (by omega) u).mp p;omega)];omega

theorem Post.endFew (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Post a c r y P) (d : y=a-3) :
    Loss a c off (duo a c P (2*a-1) a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.mode;have := f.eb;have := f.ec
  have p := f.low s (i:=0) (by omega)
  have n : above a (duo a c P (2*a-1) a)+2=above a P :=
    duoCount (f.last s) p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb
  have g := duoFrame (x:=2*a-1) (y:=a) f.toFrame (by omega) (by omega)
  refine (hh.pure g ?_).mpr ⟨by omega,Hall.classify s ll hl g ?_ ?_⟩
  · intro i q; by_cases j : i<2*a
    · exact j
    have e := f.roof _ q.1.1; have := q.2; unfold D at this; omega
  · rintro i j ⟨u,r,⟨_,b0,b',_,o⟩|⟨v,_⟩⟩
    · have e : U a (duo a c P (2*a-1) a) i+1=U a P i :=
        popDrop (by omega) (by omega) p (fun z l r => by
          rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      rw [f.prefixB s (by omega)] at e
      unfold H at r
      by_cases h : a+k a c+i≤2*a-3
      · rw [Gap.add _ (j:=2*a-3) h (by omega),popfull (r:=2*a-3) (by
          intro z l v; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
            ((f.cols _ (by omega) (by omega)).mpr (by omega))),
          pop0 (l:=2*a-3) (by
            intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1
            have := p.1.2; unfold D at this; omega)] at r
        omega
      rw [pop0 (by intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1; have := p.1.2; unfold D at this; omega)] at r
      omega
    exact v.2 (by unfold D; omega)
  intro i j o
  exact o.blocksK ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((f.cols _ (by omega) (by omega)).mpr (by omega)))

theorem Post.tip (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Post a c r y P) : won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.mode;have := f.eb;have := f.ec
  rcases f.mode with g|g
  · apply returnArc s ll hl tl ol f.toFrame (fun z p=>by have := f.roof _ p;omega)
      (b:=1) (w:=c-4) rfl (by omega) (by omega) (by omega) f.eb (f.last s)
      (fun i d=>f.low s (by omega)) (by rw [f.prefixB s (by omega)];omega) _
      f.two (by omega) (by omega) f.zero _ (by omega) f.one (.inl rfl)
      (.inr (.inr (.inl (fun p=>by have := f.roof _ p;omega)))) f.front
    · have n : H a c P (c-4)+1=2*a-(a+k a c+(c-4)) := Spine.missingCount (i:=2*a-2)
        (by omega) (by omega) (by intro z l v;rw [f.cols _ (by omega) v];omega)
      omega
    intro i b;rw [show 2*a+i=2*a by omega];exact f.zero
  exact done (survives (f.low s (i:=0) (by omega)) (by omega) (by omega)) (f.endFew s ll hl hh g)
end
end NearPass.Anchor.Gap
