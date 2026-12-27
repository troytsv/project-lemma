import NearLineMiddleAnchorPenSmall
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000
theorem Small.endMany (s : Size a c) (f : Small a c l m y P) (d : y<k a c+(m-1)) :
    Ret a c l (m-1) (duo a c P (2*a-1) (2*a+(m-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  let Q := duo a c P (2*a-1) (2*a+(m-1))
  have w : ∀ z, a≤z → z<2*a-1 →
      (Q z ↔ z≠a+m ∧ z≠a+y ∧ z≠2*a-2) := by
    intro z l r
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.cols _ l (by omega))
  have low : ∀ z, a≤z → z<a+m → Q z := fun z j u =>
    (w z j (by omega)).mpr (by omega)
  have withC : ∀ z, 2*a≤z → (Q z ↔ z<2*a+(m-1) ∧ z≠2*a+l) := by
    intro z b
    unfold Q; rw [duoEq,f.row z b]; unfold D; omega
  have e : above a Q+1=above a P := popDrop (by omega) (by omega) (f.last s)
    (fun z l v => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  have := f.evenB s
  have bd : ∀ z, Q z → z<2*a+(m-1) := by
    intro z p; by_cases g : z<2*a
    · omega
    exact ((withC _ (by omega)).mp p).1
  change Ret a c l (m-1) Q
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun z p => by have := bd _ p; omega,
    f.odd,by omega,by omega,by omega,fun p => p.1.2 (.inl rfl),
    low _ (by omega) (by omega), (withC _ (by omega)).mpr (by omega),
    low _ (by omega) (by omega),?_,?_,?_,?_,?_,?_⟩
  · intro i j v n; exact iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
  · unfold U; rw [popfull (fun z j u => low _ j (by omega))]; omega
  · have g : H a c Q (m-1) = pop Q (a+k a c+(m-1)) (2*a-2) := by
      unfold H
      rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),
        pop0 (l:=2*a-2) (by
          intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1
          have := p.1.2; unfold D at this; omega),Nat.add_zero]
    rw [g,popfull (fun z j u => (w _ (by omega) (by omega)).mpr (by omega))]
    omega
  · intro i v w g
    have j : i<m-1 := by
      by_cases d : i<m-1
      · exact d
      have h : pop Q (2*a) (2*a+(m-1))+1=2*a+(m-1)-2*a :=
        Spine.missingCount (i:=2*a+l) (by omega) (by omega)
          (by intro z l u; rw [withC _ l]; omega)
      unfold T at g
      rw [Gap.add _ (j:=2*a+(m-1)) (by omega) (by omega),pop0 (l:=2*a+(m-1)) 
        (by intro z l _ p; have := bd z p; omega)] at g
      omega
    have d : i<l ∧ i%2=0 ∨ l+1<i := by
      unfold T at g
      by_cases v : i≤l
      · rw [popfull (fun z j h => (withC z j).mpr (by omega))] at g
        omega
      have h : pop Q (2*a) (2*a+i)+1=2*a+i-2*a := Spine.missingCount (i:=2*a+l)
        (by omega) (by omega) (by intro z j h; rw [withC _ j]; omega)
      omega
    exact ⟨by omega,by omega,(withC _ (by omega)).mpr (by omega),
      (withC _ (by omega)).mpr (by omega),by omega,d⟩
  · unfold F; rw [pop0 (by intro z l _ p; have := bd z p; omega)]
  intro i _ _ j p; have := bd _ p.2; omega

theorem Small.endFew (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Small a c l m y P) (d : k a c+(m-1)≤y) :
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
    have e := (f.row _ (by omega)).mp q.1.1; have := q.2; unfold D at this; omega
  · rintro i j ⟨u,r,⟨_,b0,b',_,o⟩|⟨v,_⟩⟩
    · have e : U a (duo a c P (2*a-1) a) i+1=U a P i :=
        popDrop (by omega) (by omega) p (fun z l r => by
          rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      have pc := f.prefixB s (i:=i) (by omega)
      rw [ite_eq_right (by omega : ¬y<i)] at pc
      unfold H at r
      by_cases t : a+k a c+i<2*a-2
      · rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),pop0 (l:=2*a-2) (by
            intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1
            have := p.1.2; unfold D at this; omega)] at r
        by_cases n : k a c+i≤y
        · have v : pop (duo a c P (2*a-1) a) (a+k a c+i) (2*a-2)+1=2*a-2-(a+k a c+i) :=
            Spine.missingCount (i:=a+y) (by omega) (by omega) (by
              intro z j u;rw [duoSame (by omega) (by omega) (by omega) (by omega),
                f.cols _ (by omega) (by omega)]; omega)
          split at pc <;> omega
        rw [popfull (P:=duo a c P (2*a-1) a) (l:=a+k a c+i) (r:=2*a-2) (by
          intro z j u
          exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.yes (by omega) (by omega) (by omega) (by omega) (by omega)))] at r
        split at pc <;> omega
      rw [pop0 (P:=duo a c P (2*a-1) a) (l:=a+k a c+i) (r:=2*a) (by intro z b u p; have := (f.cols _ (by omega) u).mp p.1.1; have := p.1.2; unfold D at this; omega)] at r
      omega
    exact v.2 (by unfold D; omega)
  intro i j o
  exact o.blocksK ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.yes (by omega) (by omega) (by omega) (by omega) (by omega)))

end
end NearPass.Anchor.Pen
