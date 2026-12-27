import NearLineMiddleAnchorGapWideB
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Hot.start (s : Size a c) (tl : TwoRowsLaw a c) (f : Hot a c h y t P) :
    pair a c P (2*a) (2*a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P (2*a) (2*a+1)
  have strict : ∀ i,Left a c Q i → ∀ j,Right a c Q j → i<j :=
    fun i p j q=>f.strict s _ ⟨p.1,p.2.1.1⟩ _ ⟨q.1,q.2.1.1⟩
  have n : L a c Q+2=L a c P :=
    duoCount f.c0 f.c1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have eb : above a Q=above a P := popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  have far : F a c Q=F a c P := popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  have := f.count;have := f.ec s
  apply both f.c0 f.c1 (by omega) (by omega) (by omega)
  apply (tl (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),
    fun z p=>f.roof s z p.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.prefixB 0 (by omega)),fun p=>p.1.2 (.inl rfl)⟩).mpr
  refine .inr ⟨by omega,by omega,by omega,?_,?_⟩
  · intro i d v e
    by_cases m : h≤i
    · have := tAll (P:=Q) v (fun j p=>by
        apply Classical.byContradiction;intro w
        exact f.near _ (by omega) (by have := p.1;omega) p.2.1.1)
      omega
    have := vAll (P:=Q) (t:=i) s (fun j q=>by have := f.far _ (by omega) q.2.1.1;omega)
    omega
  obtain ⟨z,l,u,p,d⟩:=popMin (show pop P (2*a+2) (2*a+h)≠0 from
    fun w=>popVoid w (by omega) (by omega) f.tip)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
  have min : Two.First a c Q i := by
    refine ⟨⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p⟩,?_⟩
    intro j q
    apply Classical.byContradiction;intro x
    have := q.2.2;have w := q.2.1.2;unfold D at this w
    exact d _ (by omega) (by omega) q.2.1.1
  refine ⟨i,min,?_,fun j q=>.inl (strict _ min.mem _ q)⟩
  by_cases o : i%2=0
  · exact o
  have w := f.cp (2*a+i-1) (by omega) (by omega) (by omega)
  rw [show 2*a+i-1+1=2*a+i by omega] at w
  exact False.elim (d _ (by omega) (by omega) (w.mpr p))

theorem Hot.keepPair (s : Size a c) (f : Hot a c h y t P) (p : P x) (q : P z) (e : x≠z)
    (range : (2*a+2≤x ∧ x+1<2*a+(h-1) ∧ x%2=0 ∧ z=x+1) ∨
             (2*a+k a c≤x ∧ 2*a+k a c≤z)) :
    Hot a c h y t (duo a c P x z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  have u := f.roof s x p;have v := f.roof s z q
  have cp : ∀ i,i<2*a → (duo a c P x z i ↔ P i) :=
    fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.odd,f.span,f.even,f.lt,f.top,
    fun i d=>(cp _ (by omega)).mpr (f.prefixB i d),fun p=>f.first p.1.1,
    f.mid.byEq (by omega) (fun _ _ _=>cp _ (by omega)),
    ⟨(cp _ (by omega)).mpr f.pre.1,(cp _ (by omega)).mpr f.pre.2⟩,fun p=>f.second p.1.1,
    f.endB.byEq (by omega) (fun _ _ _=>cp _ (by omega)),(cp _ (by omega)).mpr f.edge,
    (cp _ (by omega)).mpr f.mB,?_,?_,fun p=>f.last p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c1,?_,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.tip,
    fun i l m p=>f.near _ l m p.1.1,fun i l p=>f.far _ l p.1.1,?_⟩
  · unfold H;rw [popEq (Q:=P) (fun _ _ d=>cp _ d)];exact f.high
  · unfold above;rw [popEq (Q:=P) (fun _ _ d=>cp _ d)];exact f.eb
  · rcases range with d|d
    · rw [d.2.2.2]
      exact f.cp.drop (i:=x) (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega)
    exact f.cp.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  rcases range with d|d
  · unfold F;rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))];exact f.count
  have n : F a c (duo a c P x z)+2=F a c P :=
    duoCount p q e d.1 u d.2 v (by omega) c
  have := f.count;omega
end
end NearPass.Anchor.Gap
