import NearLineMiddleProtectedSpineLong
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem longC (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : Long a c P)
    (v : i<c-3) (e : i%2=0) : ¬Loss a c off (cut a c P (2*a+i)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ek : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+i) (a+2*(c-1))
  have g : Frame a c Q := duoFrame u.toFrame (by omega) (by omega)
  have row : ∀ z, a≤z → z<2*a → (Q z ↔ z≠a+2*(c-1)) := by
    intro z l h;unfold Q;rw [duoBefore (by omega) (by omega),
      iff_true_intro (u.basic s l (by omega)),true_and];omega
  have mid : ∀ z, 2*a≤z → z<2*a+2*(c-1) → (Q z ↔ P z ∧ z≠2*a+i) := by
    intro z l h;unfold Q;rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _=>and_iff_left (by omega))
  have bd : ∀ z, Q z → z<2*a+2*(c-1) := by
    intro z p;have m := u.roof _ p.1.1;have := p.2;unfold D at this;omega
  have n : above a Q%2=0 := by
    have := cutCount (by omega) (by omega) row; unfold above;omega
  have w : T a Q (c-2)%2=0 := by
    have := popDrop (l:=2*a) (r:=2*a+(c-2)) (Q:=Q) (by omega) (by omega)
      (u.prefixC i v) (fun _ l h=>mid _ l (by omega))
    have := u.nearCount s; unfold T at *;omega
  have m : T a Q a%2=0 := by
    have := (u.aligned.byEq (Q:=Q) (by omega) (by
      intro z l h;rw [mid _ (by omega) h];exact and_iff_left (by omega))).even (by omega)
    unfold T at *
    rw [Gap.add _ (j:=2*a+2*(c-1)) (by omega) (by omega),
      pop0 (l:=2*a+2*(c-1)) (by intro z l h p;have := bd _ p;omega),
      Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega)]
    omega
  refine done (survives (u.prefixB (2*(c-1)) (by omega)) (by omega) (by omega)) ?_
  have br : ∀ z, Q z → z<2*a+k a c := fun z p=>by have := bd z p;omega
  by_cases d : i=0
  · subst i
    exact (hallLaw s ll hl).near g br ((row _ (by omega) (by omega)).mpr (by omega))
      (fun p=>p.1.2 (.inl rfl)) n m
  exact extra s ll hl (P:=Q) (r:=i)
    ⟨g,br,by omega,by omega,e,
      fun j l=>(mid _ (by omega) (by omega)).mpr ⟨u.prefixC _ (by omega),by omega⟩,
      fun p=>p.1.2 (.inl rfl),fun p=>u.gap p.1.1,m,w,n,
      fun j l=>(row _ (by omega) (by omega)).mpr (by omega),
      fun z l v=>(row _ (by omega) v).mpr (by omega)⟩

theorem penC (s : Size a c) (pl : Anchor.Pen.Law a c) (u : Long a c P)
    (v : i<c-3) (e : i%2=1) : ¬Loss a c off (cut a c P (2*a+i)) := by
  have := s.width;have := s.offset;have := s.even
  have ek : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+i) (2*a-2)
  have same : ∀ z, 2*a+(c-3)≤z → z<3*a-2 → (Q z ↔ P z) :=
    fun z l h=>duoSame (by omega) (by omega) (by omega) (by omega)
  refine done (survives (u.basic s (z:=2*a-2) (by omega) (by omega)) (by omega) (by omega))
    (pl.quiet (P:=Q) (l:=i) ⟨⟨duoFrame u.toFrame (by omega) (by omega),by omega,v,e,?_,?_⟩,
      by rw [popEq same];exact u.middle s, fun p=>False.elim (u.gap p.1.1),?_,?_⟩)
  · intro j h;unfold Q;rw [duoBefore (by omega) (by omega),iff_true_intro (u.prefixB j h),true_and];omega
  · intro j h;unfold Q;rw [duoBefore (by omega) (by omega),iff_true_intro (u.prefixC j h),true_and];omega
  · intro y z;exact (same _ (by omega) (by omega)).mpr ((u.guard y.1.1).mpr z.1.1)
  intro z p;have := u.roof _ p.1.1;have := p.2;unfold D at this;omega

#print axioms longC
#print axioms penC
end
end NearPass.SpineBand
