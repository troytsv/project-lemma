import NearLineMiddleProtectedSpineBand
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem centerOdd (s : Size a c) (u : Long a c P) (l : c-2<i) (h : i<2*(c-1)) (e : i%2=0) :
    T a (cut a c P (a+i)) a%2=1 := by
  have := s.width;have := s.offset;have := s.even
  have w := u.nearCount s
  have := (u.aligned.sub (Nat.le_refl _) (show 2*a+i≤2*a+2*(c-1) by omega) rfl).even (by omega)
  unfold T at *
  rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
    pop0 (l:=2*a+i) (by intro z l h p;have := p.2;unfold D at this;omega),cPop (by omega) (by omega),
    Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega)]
  omega

theorem endOdd (s : Size a c) (u : Long a c P) (v : i=a-2 ∨ i=a-1 ∧ ¬P (3*a-1)) :
    T a (cut a c P (a+i)) a%2=1 := by
  have := s.width;have := s.offset;have := s.even;have := u.middle s
  unfold T
  rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),
    pop0 (l:=3*a-2) (by
      intro z l h p;have d := p.2;unfold D at d
      rcases v with v|⟨v,w⟩
      · omega
      by_cases d : z=3*a-1
      · exact w (d ▸ p.1)
      exact w (u.last.mp ((show z=3*a-2 by omega) ▸ p.1))),cPop (by omega) (by omega),
    Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    popfull (r:=2*a+(c-3)) (fun _ l h=>u.basic s (by omega) h)]
  omega

theorem endTail (s : Size a c) (law : TailLaw a c) (u : Long a c P) (p : P (3*a-1)) :
    ¬Loss a c off (cut a c P (a+(a-1))) := by
  have := s.width;have := s.offset;have := s.even
  have eq : k a c=a+1-c := rfl
  let Q := duo a c P (a+(a-1)) (a+(c-3))
  have low : ∀ z, 2*a≤z → z<2*a+(c-3) → Q z :=
    fun _ l h=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.basic s (by omega) h)
  refine done (survives (u.prefixB (c-3) (by omega)) (by omega) (by omega))
    (law (P:=Q) (h:=c-3) (r:=c-3) ⟨duoFrame u.toFrame (by omega) (by omega),.inr ⟨rfl,rfl⟩,
      ?_,low _ (by omega) (by omega),low _ (by omega) (by omega),
      fun _ _ _ _=>iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega)),
      low _ (by omega) (by omega),?_,?_⟩)
  · intro i v;unfold Q;rw [duoBefore (by omega) (by omega),iff_true_intro (u.prefixB _ v),true_and];omega
  · unfold Q;rw [show 2*a+k a c+(c-3)=3*a-2 by omega,duoEq]
    exact ⟨u.last.mpr p,by unfold D;omega,by unfold D;omega⟩
  intro z q;have := u.roof _ q.1.1;have m := q.1.2;have v := q.2;unfold D at m v;omega

theorem longB (s : Size a c) (tw : TwoRowsLaw a c) (pl : ProtectedLaw a c)
    (first : Anchor.Spine.Law a c) (tail : TailLaw a c)
    (u : Long a c P) (l : c-2≤i) (h : i<a) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even
  by_cases v : i=c-2
  · subst i
    exact fun t=>(recursion.mp t).2 ⟨_,(cPairW s pl u (i:=2*(c-1)) (by omega) (by omega)).1⟩
  by_cases k : i<2*(c-1)
  · by_cases t : i%2=0
    · exact u.safeB s tw (by omega) h (centerOdd s u (by omega) k t)
    exact fun p=>(recursion.mp p).2 ⟨_,(cPairFirst s first u (by omega) k (by omega)).2⟩
  by_cases g : i≤a-3
  · exact fun p=>(recursion.mp p).2 ⟨_,(cPairW s pl u (by omega) g).2⟩
  by_cases m : i=a-1 ∧ P (3*a-1)
  · rw [m.1];exact endTail s tail u m.2
  exact u.safeB s tw (by omega) h (endOdd s u (by
    by_cases r : i=a-1
    · exact .inr ⟨r,fun p=>m ⟨r,p⟩⟩
    omega))

#print axioms longB
end
end NearPass.SpineBand
