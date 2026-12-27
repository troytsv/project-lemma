import NearLineMiddleFringeFlexIceDone
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex
open Anchor.Gap
theorem Fire.tailB (s : Size a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Fire a c h y t P) (l : 2≤i) (u : i<a) (p : P (a+i)) :
    won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := cut a c P (a+i)
  have q0 : Q (2*a) := survives f.c0 (by omega) (by omega)
  have q1 : Q (2*a+1) := survives f.c1 (by omega) (by omega)
  have b0 : Q a := survives (f.prefixB 0 (by omega)) (by omega) (by omega)
  have eb : above a Q%2=0 := by
    have r : above a Q+1=above a P := dPop (by omega) (by omega) (by omega) p
    omega
  have odd : i≤h → F a c Q%2=1 := by
    intro v
    unfold F
    rw [popEq (Q:=P) (fun z d u=>by
      unfold Q;rw [bMove s (by omega) (by omega) (by omega) (by omega)]
      exact ⟨And.left,fun p=>by have := f.far z d p;exact ⟨p,by omega⟩⟩)]
    exact f.count
  by_cases cse : i=2 ∨ F a c Q%2=0
  · have e : T a Q a%2=1 := by
      rw [counts s]
      rcases cse with g|g
      · subst i
        have v : Hall.L a c Q=2 := by
          unfold Hall.L
          rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
            popfull (r:=2*a+2) (fun z l u=>by rcases show z=2*a ∨ z=2*a+1 by omega with rfl|rfl <;> assumption),
            pop0 (l:=2*a+2) (fun z l u p=>by have w:=p.2;unfold D at w;omega)]
          omega
        have := odd (by omega);omega
      have gt : h<i := by
        apply Classical.byContradiction;intro b;have := odd (by omega);omega
      have v : Hall.L a c Q=Hall.L a c P := by
        apply popEq
        intro z d u
        exact ⟨And.left,fun p=>survives p (by omega) (by
          by_cases e : z<2*a+h
          · omega
          exact False.elim (f.near z (by omega) u p))⟩
      have := f.ec s;omega
    apply done q0
    apply (tl (P:=cut a c Q (2*a)) ⟨(f.toFrame.keep (by omega)).keep (by omega),
      fun z g=>f.roof s z g.1.1,survives b0 (by omega) (by omega),fun g=>g.2 (.inl rfl)⟩).mpr
    have n : above a (cut a c Q (2*a))=above a Q := cPop (by omega) (by omega)
    have m : T a (cut a c Q (2*a)) a+1=T a Q a := dPop (by omega) (by omega) (by omega) q0
    apply oddMin (b:=1) (by omega) (by omega) _ rfl
    exact ⟨⟨by omega,survives q1 (by omega) (by omega)⟩,fun j v=>by
      have w:=v.2.2;unfold D at w;omega⟩
  have d : i≠2 := fun g=>cse (.inl g)
  have z : F a c Q%2≠0 := fun g=>cse (.inr g)
  apply Pen.clearToOdd (P:=Q) s ol (f.toFrame.keep (by omega)) b0 q0 (fun z p=>f.roof s z p.1) eb
    (fun p=>f.last p.1) (by omega) (survives (f.prefixB 1 (by omega)) (by omega) (by omega))
    (survives (f.prefixB 2 (by omega)) (by omega) (by omega))
  intro j g;have := f.far _ (by omega) g.2.1;omega

theorem Fire.start (s : Size a c) (tl : TwoRowsLaw a c) (f : Fire a c h y t P) :
    pair a c P (2*a) (2*a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P (2*a) (2*a+1)
  have strict : ∀ i,Left a c Q i → ∀ j,Right a c Q j → i<j :=
    fun i p j q=>f.strict s _ ⟨p.1,p.2.1.1⟩ _ ⟨q.1,q.2.1.1⟩
  have n : Hall.L a c Q+2=Hall.L a c P :=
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

theorem Fire.keepPair (s : Size a c) (f : Fire a c h y t P) (p : P x) (q : P z) (e : x≠z)
    (range : (2*a+2≤x ∧ x+1<2*a+(h-1) ∧ x%2=0 ∧ z=x+1) ∨
             (2*a+k a c≤x ∧ 2*a+k a c≤z)) :
    Fire a c h y t (duo a c P x z) := by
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
    runEq f.endB (fun _ _ _=>cp _ (by omega)),(cp _ (by omega)).mpr f.edge,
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

theorem Fire.evenC (s : Size a c) (pl : ProtectedLaw a c) (f : Fire a c h y t P)
    (l : 2≤i) (u : i<h) (e : i%2=0) (p : P (2*a+i)) :
    won a c (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P (2*a+i) (a+(c-1))
  have roof : ∀ z,Q z → z<2*a+h := by
    intro z q
    apply Classical.byContradiction;intro d
    by_cases r : z<2*a+k a c
    · exact f.near _ (by omega) r q.1.1
    have := f.roof s z q.1.1
    have w:=q.2; unfold D at w;omega
  have cp : ∀ z,z<a+(c-1) → (Q z ↔ P z) :=
    fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have cl : ∀ z,z<2*a+i → 2*a≤z → (Q z ↔ P z) :=
    fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have eb : above a Q%2=0 := by
    have q : cut a c P (2*a+i) (a+(c-1)) := survives f.mB (by omega) (by omega)
    have n : above a Q+1=above a (cut a c P (2*a+i)) :=
      dPop (by omega) (by omega) (by omega) q
    have m : above a (cut a c P (2*a+i))=above a P := cPop (by omega) (by omega)
    omega
  have ec : T a Q a%2=0 := by
    have n : Hall.L a c (cut a c P (2*a+i))+1=Hall.L a c P :=
      dPop (by omega) (by omega) (by omega) p
    have m : Hall.L a c Q=Hall.L a c (cut a c P (2*a+i)) := by
      apply popEq
      intro z d r
      refine ⟨And.left,fun q=>survives q (by omega) ?_⟩
      apply Classical.byContradiction;intro w
      exact f.near _ (by omega) r q.1
    have v : F a c Q=0 := pop0 (fun z d _ q=>by have := roof z q;omega)
    have := f.ec s;rw [counts s];omega
  obtain ⟨r,d,b,o,g,n⟩ := firstRowGap ((cl _ (by omega) (by omega)).mpr f.c0)
    (b:=i) (fun q=>q.1.2 (.inl rfl)) e
    (((wholeRow f.c0 f.c1 f.cp).sub (Nat.le_refl _) (by omega) rfl).byEq (by omega)
      (fun _ l u=>cl _ u l))
  apply done (survives (a:=a) (c:=c) (x:=2*a+i) f.mB (by omega) (by omega))
  apply pl.even (P:=Q) (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun z q=>by have := roof z q;omega) d (by omega) o g n ec eb
    (fun q=>False.elim (f.last q.1.1))
  refine Flex.matchRight s (b:=h-1) (y:=y) (by omega) (by omega) (by omega) f.even
    (by omega) ((cp _ (by omega)).mpr (f.prefixB _ (by omega)))
    (fun q=>f.first (by rw [show h-1+1=h by omega] at q;exact q.1.1))
    ?_ (runEq f.endB (fun _ _ _=>cp _ (by omega))) o
  intro j v t z w
  apply (cp _ (by omega)).mpr
  by_cases m : j≤h
  · exact f.prefixB _ (by omega)
  by_cases b : j=y-1
  · rw [show j-1=y-2 by omega];exact f.pre.1
  have n := f.mid (a+(j-1)) (by omega) (by omega) (by omega)
  rw [show a+(j-1)+1=a+j by omega] at n
  exact n.mpr w.1.1

theorem Fire.finalFar (s : Size a c) (f : Fire a c h y t P)
    (l : 2*a+k a c≤z) (_p : P z)
    (last : ∀ x,2*a+k a c≤x → P x → x=z) :
    Ice a c y (duo a c P z (a+(h-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P z (a+(h-1))
  have roof : ∀ i,Q i → i<2*a+(h-1) := by
    intro i q
    by_cases d : 2*a+k a c≤i
    · exact False.elim (q.1.2 (.inl (last i d q.1.1).symm))
    have w:=q.2;unfold D at w;omega
  have cp : ∀ i,i<2*a+(h-1) → i≠a+(h-1) → (Q i ↔ P i) :=
    fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,f.even,?_,?_,
    fun q=>f.last q.1.1,(cp _ (by omega) (by omega)).mpr (f.prefixB 0 (by omega)),
    (cp _ (by omega) (by omega)).mpr (f.prefixB 1 (by omega)),
    (cp _ (by omega) (by omega)).mpr f.pre.1,(cp _ (by omega) (by omega)).mpr f.pre.2,
    fun q=>f.second q.1.1,(cp _ (by omega) (by omega)).mpr f.edge,?_,
    runEq f.endB (fun _ _ _=>cp _ (by omega) (by omega)),
    (cp _ (by omega) (by omega)).mpr f.c0,(cp _ (by omega) (by omega)).mpr f.c1,?_,
    fun i q=>by have := roof i q;omega⟩
  · have q : cut a c P z (a+(h-1)) := survives (f.prefixB _ (by omega)) (by omega) (by omega)
    have n : above a (duo a c P z (a+(h-1)))+1=above a (cut a c P z) :=
      dPop (by omega) (by omega) (by omega) q
    have m : above a (cut a c P z)=above a P := cPop (by omega) (by omega)
    omega
  · unfold H;rw [popEq (Q:=P) (fun _ _ _=>cp _ (by omega) (by omega))];exact f.high
  · apply f.fill s
    intro i d v;rw [duoBefore (by omega) (by omega),and_iff_right (show i≠z by omega)]
  intro i d v e
  by_cases m : i<2*a+(h-1)
  · change Q i ↔ Q (i+1)
    rw [cp _ (by omega) (by omega),cp _ (by omega) (by omega)]
    exact f.cp _ d m e
  exact iff_of_false (fun q=>by have := roof _ q;omega) (fun q=>by have := roof _ q;omega)

theorem fire (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Fire a c h y t P) :
    Loss a c off P := by
  apply Anchor.solve (Fire a c h y t) _ f
  intro Q f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  refine ⟨fun z p=>by have := f.roof s z p;omega,LowC.aQuiet s ll hl f.toFrame (f.prefixB 0 (by omega))
    (fun _ _ _ p=>False.elim (f.last p)),?_⟩
  intro z l p
  have := f.roof s z p
  by_cases r : z<2*a
  · by_cases g : z=a
    · subst z;exact .inl (f.atZero s ll)
    by_cases g : z=a+1
    · subst z;exact .inl (f.atOne s ol)
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    exact .inl (f.tailB s tl ol (by omega) (by omega) p)
  by_cases d : 2*a+k a c≤z
  · by_cases last : ∀ x,2*a+k a c≤x → Q x → x=z
    · exact .inl (done (survives (f.prefixB (h-1) (by omega)) (by omega) (by omega))
        (ice s ll hl hh pl tl ol (f.finalFar s d p last)))
    obtain ⟨x,u,q,n⟩ : ∃ x,2*a+k a c≤x ∧ Q x ∧ x≠z := by
      apply Classical.byContradiction;intro w
      exact last (fun x u q=>Classical.byContradiction (fun n=>w ⟨x,u,q,n⟩))
    have := f.roof s x q
    exact again p q n.symm (by omega) (by omega) (.inl rfl) (f.keepPair s p q n.symm (.inr ⟨d,u⟩))
  have m : z<2*a+h := by
    apply Classical.byContradiction;intro w;exact f.near _ (by omega) (by omega) p
  by_cases g : z=2*a
  · subst z;have v:=(f.start s tl).1;exact .inl (done v.1 v.2)
  by_cases g : z=2*a+1
  · subst z;have v:=(f.start s tl).2;exact .inl (done v.1 v.2)
  by_cases w : z%2=0
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact .inl (f.evenC s pl (by omega) (by omega) (by omega) p)
  obtain ⟨i,d,u,e,q,t,n⟩:=f.cp.mate p (by omega) (by omega) (by omega)
  exact again q t (by omega) (by omega) (by omega) n
    (f.keepPair s q t (by omega) (.inl ⟨d,u,by omega,rfl⟩))



#print axioms fire
end Flex
end
end NearPass.Index
