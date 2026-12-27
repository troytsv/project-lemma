import NearLineMiddleAnchorGapArchEntry
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Arching.fill (s : Size a c) (f : Arching a c h y t P)
    (w : ∀ z,a+2≤z → z<a+(y-1) → (Q z ↔ P z ∧ z≠a+(h-1))) :
    pairs Q (a+2) (a+(y-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  intro z l u e
  rw [w _ l u,w _ (by omega) (by omega)]
  by_cases n : z=a+(h-1)
  · rw [show z+1=a+h by omega]
    exact iff_of_false (fun p=>p.2 n) (fun p=>f.first p.1)
  rw [and_iff_left n,and_iff_left (by omega)]
  by_cases k : z<a+(h-1)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [Nat.add_assoc]
    exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))
  exact f.mid _ (by omega) u (by omega)

theorem Arching.atZero (s : Size a c) (ll : LowLaw a c) (f : Arching a c h y t P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  apply oddZero s ll f.toFrame (f.prefixB 0 (by omega)) (t:=2) (by omega) (by omega) _ f.high
    ⟨1,by omega,⟨survives (f.prefixB 1 (by omega)) (by omega) (by omega),
    fun i m p=>p.2 (.inl (by omega))⟩,rfl⟩
  unfold U
  rw [popfull (fun z l u=>by obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.prefixB _ (by omega))]
  omega

theorem Arching.atOne (s : Size a c) (ol : OriginLaw a c) (f : Arching a c h y t P) :
    won a c (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P (a+1) (a+(h-1))
  have n : P (a+(h-1)) := f.prefixB _ (by omega)
  have d : cut a c P (a+1) (a+(h-1)) := survives n (by omega) (by omega)
  have b0 : Q a := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB 0 (by omega))
  have yy : cut a c Q a (a+(y-1)) := survives ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre)
    (by omega) (by omega)
  have m : pairs (cut a c Q a) (a+2) (a+(y-1)) := by
    apply f.fill s
    intro z l u
    unfold Q duo cut
    apply Iff.intro
    · intro p;exact ⟨p.1.1.1,fun e=>p.1.2 (.inl e.symm)⟩
    rintro ⟨p,n⟩;exact ⟨⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
  obtain ⟨b,bm,e⟩:=pairStart s (by omega) (by omega) (by omega) yy m
    (fun p=>p.2 (.inl rfl)) (fun p=>p.1.1.2 (.inl rfl))
  apply done d
  apply ol.odd (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),b0,
    fun p=>f.last p.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0,
    fun z p=>f.roof s z p.1.1,fun z p _=>by have w:=p.1.2;unfold D at w;omega⟩ _ _ bm e
  · have n := duoCount (l:=a) (r:=2*a) (a:=a) (f.prefixB 1 (by omega)) n (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold above at *;unfold Q;omega
  unfold F
  rw [popEq (Q:=P) (fun z l u=>by
    rw [show Q=duo a c P (a+1) (a+(h-1)) by rfl,duoEq]
    exact ⟨And.left,fun p=>by have := f.far z l p;exact ⟨p,by unfold D;omega⟩⟩)]
  exact f.count
theorem Arching.tailB (s : Size a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Arching a c h y t P) (l : 2≤i) (u : i<a) (p : P (a+i)) :
    won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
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
        have v : L a c Q=2 := by
          unfold L
          rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
            popfull (r:=2*a+2) (fun z l u=>by rcases show z=2*a ∨ z=2*a+1 by omega with rfl|rfl <;> assumption),
            pop0 (l:=2*a+2) (fun z l u p=>by have w:=p.2;unfold D at w;omega)]
          omega
        have := odd (by omega);omega
      have gt : h<i := by
        apply Classical.byContradiction;intro b;have := odd (by omega);omega
      have v : L a c Q=L a c P := by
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
end
end NearPass.Anchor.Gap
