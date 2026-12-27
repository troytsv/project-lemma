import NearLineMiddleAnchorGapWideGuard
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Cool.halt (s : Size a c) (pl : ProtectedLaw a c) (f : Cool a c y P)
    (u : a+(c-3)≤z) (v : z<2*a) (m : P z) :
    pair a c P (a+(y-1)) z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  let Q := duo a c P (a+(y-1)) z
  have w : ∀ i,i<2*a+(y-2) → 2*a≤i → (Q i ↔ P i) :=
    fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have copy : ∀ i,2*a≤i → i<2*a+a → (Q i ↔ P i) := by
    intro i d _
    refine ⟨fun p=>p.1.1,fun p=>(w i (f.roof i p) d).mpr p⟩
  obtain ⟨r,l,b,e,p,n⟩ := firstRowGap f.c0 (b:=y-2)
    (fun t=>by have := f.roof _ t;omega) (by omega) f.whole
  apply both f.stop m (by omega) (by omega) (by omega)
  apply pl.even (P:=Q) (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun i q=>by have := f.roof _ q.1.1;omega) l (by omega) e
    (fun i j=>(copy _ (by omega) (by omega)).mpr (p i j))
    (fun q=>n q.1.1) _ _ (fun q=>False.elim (f.last q.1.1))
  · refine matchRight s b (by omega) f.top f.even (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guard)
      (fun p=>p.1.2 (.inl (by omega))) ?_ ?_ e
    · intro j d t o p
      have : j≠y-1 := fun t=>p.1.2 (.inl (by omega))
      have n := f.left (a+(j-1)) (by omega) (by omega) (by omega)
      rw [show a+(j-1)+1=a+j by omega] at n
      exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (n.mpr p.1.1)
    exact f.right.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  · unfold T;rw [popEq copy];exact f.ec s
  have n := duoCount (l:=a) (r:=2*a) (a:=a) f.stop m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  unfold above at *;unfold Q;omega

theorem cool (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Cool a c y P) :
    Loss a c off P := by
  apply solve (Cool a c y) _ f
  intro Q f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  refine ⟨fun z p=>by have := f.roof z p;omega,LowC.aQuiet s ll hl f.toFrame f.b0
    (fun _ _ _ p=>False.elim (f.last p)),?_⟩
  intro z l p
  by_cases r : 2*a≤z
  · exact .inl (meetC s hh f.toFrame (fun z p=>by have := f.roof z p;omega) f.eb (f.ec s) f.b0 f.c0 r p)
  by_cases g : z=a
  · subst z;exact .inl (done (f.start s ol).1.1 (f.start s ol).1.2)
  by_cases g : z=a+1
  · subst z;exact .inl (done (f.start s ol).2.1 (f.start s ol).2.2)
  by_cases g : z<a+(y-2)
  · obtain ⟨i,d,u,e,q,t,n⟩ := f.left.mate p (by omega) g (by omega)
    exact again q t (by omega) (by omega) (by omega) n (f.keepPair s q t (.inl ⟨d,u,e⟩))
  by_cases g : z=a+(y-2)
  · subst z;exact .inl (f.gate s ll hl tl ol)
  by_cases g : z=a+(y-1)
  · subst z;have v := (f.halt s pl (Nat.le_refl _) (by omega) f.edge).1
    exact .inl (done v.1 v.2)
  have n : z≠a+y := fun t=>f.none (t ▸ p)
  by_cases g : z<a+(c-3)
  · obtain ⟨i,d,u,e,q,t,n⟩ := f.right.mate p (by omega) g (by omega)
    exact again q t (by omega) (by omega) (by omega) n (f.keepPair s q t (.inr ⟨d,u,e⟩))
  have v := (f.halt s pl (by omega) (by omega) p).2
  exact .inl (done v.1 v.2)
end
end NearPass.Anchor.Gap
