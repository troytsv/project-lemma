import NearLineMiddleAnchorPenFork
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem retSimple (s : Size a c) (f : Frame a c P) (b0 : P a) (q : P (2*a))
    (l : b%2=1) (u : b+1≤c-2) (p : P (a+b))
    (e : above a P%2=1) (m : ¬P (2*a-1))
    (lo : U a P (b+1)%2=0) (hi : H a c P (b+1)%2=1)
    (bp : pairs P (a+1) (a+b)) (r : t≤k a c) (o : t%2=1)
    (cp : pairs P (2*a+1) (2*a+t)) (gap : ¬P (2*a+b))
    (roof : ∀ z, P z → z<2*a+t) :
    Ret a c b (b+1) P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine ⟨f,fun z p => by have := roof z p; omega,l,by omega,u,e,m,b0,q,p,bp,lo,hi,?_,
    by unfold F; rw [pop0 (by intro z l v p; have := roof z p; omega)],?_⟩
  · intro i v w d
    have j : i<t := by
      by_cases g : i<t
      · exact g
      have n := oddFrom q (by omega) cp (by omega)
      unfold T at d
      rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),
        pop0 (l:=2*a+t) (by intro z l v p; have := roof z p; omega)] at d
      omega
    obtain ⟨_,k',w'⟩ := splitShift (x:=2*a+i) cp q o (by omega) (by omega) d
    have n : i≠b+1 := fun g => gap (by rwa [show 2*a+b=2*a+i-1 by omega])
    have y := cp (2*a+i-1) (by omega) (by omega) (by omega)
    rw [show 2*a+i-1+1=2*a+i by omega] at y
    exact ⟨by omega,by omega,by rwa [show 2*a+(i-1)=2*a+i-1 by omega],y.mp w',n,by omega⟩
  intro i _ _ j p
  have := roof _ p.2; omega

theorem Fork.endMany (s : Size a c) (f : Fork a c l m y P) (d : y≠a-3) :
    Ret a c l (l+1) (duo a c P (2*a-1) (2*a+(l+1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  let n := if m=c-1 then c-1 else c-3
  have rn : n=c-1 ∨ n=c-3 := by unfold n; split <;> omega
  let Q := duo a c P (2*a-1) (2*a+(l+1))
  have w : ∀ z, a≤z → z<2*a-1 →
      (Q z ↔ z≠a+m ∧ z≠a+y ∧ z≠2*a-2) := by
    intro z l r
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.cols _ l (by omega))
  have low : ∀ z, a≤z → z<a+(c-2) → Q z := fun z j u =>
    (w z j (by omega)).mpr (by omega)
  have withC : ∀ z, 2*a≤z → (Q z ↔ z<2*a+n ∧ z≠2*a+l ∧ z≠2*a+(l+1)) := by
    intro z b
    unfold Q; rw [duoEq,f.row z b]; unfold D n; split <;> omega
  have e : above a Q+1=above a P := popDrop (by omega) (by omega) (f.last s)
    (fun z l v => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  have := f.evenB s
  refine retSimple s (P:=Q) (t:=n) (duoFrame f.toFrame (by omega) (by omega))
    (low _ (by omega) (by omega))
    ((withC _ (by omega)).mpr ⟨by omega,by omega,by omega⟩)
    f.odd (by omega) (low _ (by omega) (by omega)) (by omega)
    (fun p => p.1.2 (.inl rfl)) ?_ ?_ ?_ (by omega) (by omega) ?_ ?_ ?_
  · unfold U; rw [popfull (fun z j u => low _ j (by omega))]; omega
  · have g : H a c Q (l+1) = pop Q (a+k a c+(l+1)) (2*a-2) := by
      unfold H
      rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),
        pop0 (l:=2*a-2) (by
          intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1
          have := p.1.2; unfold D at this; omega),Nat.add_zero]
    rw [g,popfull (fun z j u => (w _ (by omega) (by omega)).mpr (by omega))]
    omega
  · intro i j v n; exact iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
  · intro i j v o; rw [withC _ (by omega),withC _ (by omega)]; omega
  · intro p; have := (withC _ (by omega)).mp p; omega
  intro z p; by_cases g : z<2*a
  · omega
  exact ((withC _ (by omega)).mp p).1

theorem Fork.endFew (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Fork a c l m y P) (d : y=a-3) :
    Loss a c off (duo a c P (2*a-1) a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  have p := f.yes (i:=a) (by omega) (by omega) (by omega) (by omega) (by omega)
  have n : above a (duo a c P (2*a-1) a)+2=above a P :=
    duoCount (f.last s) p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.evenB s
  have g := duoFrame (x:=2*a-1) (y:=a) f.toFrame (by omega) (by omega)
  refine (hh.pure g ?_).mpr ⟨by omega,Hall.classify s ll hl g ?_ ?_⟩
  · intro i q; by_cases j : i<2*a
    · exact j
    have e := (f.row _ (by omega)).mp q.1.1; have := q.2; unfold D at this; split at e <;> omega
  · rintro i j ⟨u,r,⟨_,b0,b',_,o⟩|⟨v,_⟩⟩
    · have e : U a (duo a c P (2*a-1) a) i+1=U a P i :=
        popDrop (by omega) (by omega) p (fun z l r => by
          rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      rw [f.prefixB s (by omega)] at e
      unfold H at r
      by_cases h : a+k a c+i≤2*a-3
      · rw [Gap.add _ (j:=2*a-3) h (by omega),popfull (r:=2*a-3) (by
          intro z l v; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
            (f.yes (by omega) (by omega) (by omega) (by omega) (by omega))),
          pop0 (l:=2*a-3) (by
            intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1
            have := p.1.2; unfold D at this; omega)] at r
        omega
      rw [pop0 (by intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1; have := p.1.2; unfold D at this; omega)] at r
      omega
    exact v.2 (by unfold D; omega)
  intro i j o
  exact o.blocksK ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.yes (by omega) (by omega) (by omega) (by omega) (by omega)))

end
end NearPass.Anchor.Pen
