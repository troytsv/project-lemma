import NearLineMiddleHingeOddCounts
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem oneEnd (s : Size a c) (h : Split a c r P)
    (e : F a c (cut a c P (2*a-2))%2=1) : Scatter a c r P ∧ P (a+(c-3)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have unique : (P (3*a-2) → ¬P (3*a-1)) ∧ (¬P (3*a-2) → P (3*a-1)) := by
    have f := farEven s h
    have same : F a c (cut a c P (2*a-2))=pop P (2*a+k a c) (3*a-2) := by
      unfold F
      rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),pop0 (l:=3*a-2) (by
        intro z l d p;have :=p.2;unfold D at this;omega),Nat.add_zero]
      exact cPop (by omega) (by omega)
    unfold F at f
    rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),←same,
      Gap.add _ (l:=3*a-2) (j:=3*a-1) (by omega) (by omega)] at f
    constructor
    · intro v w
      rw [popfull (l:=3*a-2) (by intro z b d;rw [show z=3*a-2 by omega];exact v),
        popfull (l:=3*a-1) (by intro z b d;rw [show z=3*a-1 by omega];exact w)] at f
      omega
    intro v;apply Classical.byContradiction;intro w
    rw [pop0 (l:=3*a-2) (by intro z b d;rw [show z=3*a-2 by omega];exact v),
        pop0 (l:=3*a-1) (by intro z b d;rw [show z=3*a-1 by omega];exact w)] at f
    omega
  rcases h.style with f|q|q
  · exact (f _ (by omega) (by omega) (unique.2 (f _ (by omega) (by omega)))).elim
  · have m : ¬P (3*a-2) :=fun p =>unique.1 p (q.last.mp p)
    exact (m (q.last.mpr (unique.2 m))).elim
  refine ⟨q,?_⟩
  by_cases b : P (3*a-2)
  · exact (q.edge b).2.2
  have f :=farEven s h
  apply Classical.byContradiction;intro w
  have g : F a c P=1 := by
    apply popSingle (by omega) (by omega) (unique.2 b)
    intro z l d p
    by_cases r : z<3*a-2
    · exact (w (Hall.forced s h.toFrame p (by omega) (by omega) (by omega) (by omega))).elim
    by_cases r : z=3*a-2
    · exact (b (r ▸ p)).elim
    omega
  omega

theorem penalty (s : Size a c) (ll : LowLaw a c) (h : Split a c r P)
    (e : F a c (cut a c P (2*a-2))%2=1) :
    goodAt a c off (cut a c P (2*a-2)) (c-3) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  obtain ⟨sc,p⟩:=oneEnd s h e
  obtain ⟨i,d,g⟩:=sc.absent
  have m : ¬P (2*a+(c-3)) :=fun q =>
    g (Hall.forced s h.toFrame q (by omega) (by omega) (by omega) (by omega))
  have v := nearOdd s h (i:=c-2) (by omega) (by omega) (by omega)
  have b := bEven s h
  unfold U at b;unfold T at v
  rw [show a+(c-2)=a+(c-3)+1 by omega,pop,ite_eq_left (by omega),bit1 p] at b
  rw [show 2*a+(c-2)=2*a+(c-3)+1 by omega,pop,ite_eq_left (by omega),bit0 m] at v
  have z : cut a c P (2*a-2) (2*a-1) :=
    survives (h.high _ (by omega) (by omega)) (by omega) (by omega)
  apply (ll _ (h.toFrame.keep (by omega)) _ (by omega)).mpr
  have n : H a c (cut a c P (2*a-2)) (c-3)=1 := by
    apply popSingle (by omega) (by omega) z
    intro z l r q;have :=q.2;unfold D at this;omega
  refine ⟨?_,by rw [n],.inr ⟨survives (h.cols 0 (by omega)) (by omega) (by omega),?_,n,z⟩⟩
  · unfold U;rw [cPop (by omega) (by omega)];omega
  unfold T;rw [cPop (by omega) (by omega)];omega

#print axioms penalty

end
end NearPass.Hinge.OddFar
