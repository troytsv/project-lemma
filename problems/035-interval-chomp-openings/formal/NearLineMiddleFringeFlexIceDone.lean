import NearLineMiddleFringeFlexIce
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex
open Anchor.Gap
theorem Ice.halt (s : Size a c) (pl : ProtectedLaw a c) (f : Ice a c y P)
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
  · refine Flex.matchRight s b (by omega) f.top f.even (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guard)
      (fun p=>p.1.2 (.inl (by omega))) ?_ ?_ e
    · intro j d t o p
      have : j≠y-1 := fun t=>p.1.2 (.inl (by omega))
      have n := f.left (a+(j-1)) (by omega) (by omega) (by omega)
      rw [show a+(j-1)+1=a+j by omega] at n
      exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (n.mpr p.1.1)
    exact runEq f.right (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  · unfold T;rw [popEq copy];exact f.ec s
  have n := duoCount (l:=a) (r:=2*a) (a:=a) f.stop m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  unfold above at *;unfold Q;omega

theorem ice (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Ice a c y P) :
    Loss a c off P := by
  apply Anchor.solve (Ice a c y) _ f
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
  · obtain ⟨_,trace⟩:=f.right
    obtain ⟨i,d,u,q,t,n,k⟩:=trace.partner (by omega) g p
    exact again q t (by omega) (by omega) (by omega) n
      (f.keepPair s q t (.inr ⟨d,u,_,k _ (fun _ _ _=>duoBefore (by omega) (by omega))⟩))
  have v := (f.halt s pl (by omega) (by omega) p).2
  exact .inl (done v.1 v.2)

theorem Fire.roof (s : Size a c) (f : Fire a c h y t P) (z : Nat) (p : P z) : z<3*a := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  by_cases g : 2*a+k a c≤z
  · have := f.far z g p;omega
  omega

theorem Fire.ec (s : Size a c) (f : Fire a c h y t P) : Hall.L a c P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  have n := (wholeRow f.c0 f.c1 f.cp).even (by omega)
  unfold Hall.L
  rw [Gap.add _ (j:=2*a+h) (by omega) (by omega),pop0 f.near,
    show 2*a+h=2*a+(h-1)+1 by omega,pop,ite_eq_left (by omega),bit1 f.tip]
  omega

theorem Fire.strict (s : Size a c) (f : Fire a c h y t P) (i : Nat) (u : Left a c P i)
    (j : Nat) (v : Right a c P j) : i<j := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  have := f.far _ (by omega) v.2
  by_cases d : i<h
  · omega
  exact False.elim (f.near _ (by omega) (by have := u.1;omega) u.2)

theorem Fire.fill (s : Size a c) (f : Fire a c h y t P)
    (w : ∀ z,a+2≤z → z<a+(y-2) → (Q z ↔ P z ∧ z≠a+(h-1))) :
    pairs Q (a+2) (a+(y-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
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

theorem Fire.atZero (s : Size a c) (ll : LowLaw a c) (f : Fire a c h y t P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  apply oddZero s ll f.toFrame (f.prefixB 0 (by omega)) (t:=2) (by omega) (by omega) _ f.high
    ⟨1,by omega,⟨survives (f.prefixB 1 (by omega)) (by omega) (by omega),
    fun i m p=>p.2 (.inl (by omega))⟩,rfl⟩
  unfold U
  rw [popfull (fun z l u=>by obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.prefixB _ (by omega))]
  omega

theorem Fire.atOne (s : Size a c) (ol : OriginLaw a c) (f : Fire a c h y t P) :
    won a c (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P (a+1) (a+(h-1))
  have n : P (a+(h-1)) := f.prefixB _ (by omega)
  have d : cut a c P (a+1) (a+(h-1)) := survives n (by omega) (by omega)
  have b0 : Q a := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB 0 (by omega))
  have yy : cut a c Q a (a+(y-2)) := survives ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1)
    (by omega) (by omega)
  have m : pairs (cut a c Q a) (a+2) (a+(y-2)) := by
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
end Flex
end
end NearPass.Index
