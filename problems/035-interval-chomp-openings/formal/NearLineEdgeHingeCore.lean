import NearLineEdgeHingeChain
import NearLineMiddleAnchorExtBridge
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem Second.lowPos (s : Size a c) (ll : LowLaw a c)
    (f : Second a c y r b P) (j : 2*a<z) (w : z<2*a+r) (p : P z) :
    won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  have u := (f.counts s).1
  have n : T a (cut a c P z) (c-2)+1=T a P (c-2) :=
    dPop (by omega) (by omega) (by omega) p
  have eq : T a P (c-2)=r := by
    unfold T; rw [f.toPacket.count s (by omega) (by omega)]; omega
  apply oneTest (t:=c-2) s ll (f.toFrame.keep (by omega))
    (survives ((f.lowC 0 (by omega)).mpr (by omega)) (by omega) (by omega))
    (survives (f.stock.high _ (by omega) (by omega)) (by omega) (by omega))
    (by omega) _ (by omega)
  · unfold H; rw [cPop (by omega) (by omega)]
    have n := f.stock.count (i:=c-2) s (by omega)
    unfold H at n; omega
  unfold U; rw [cPop (by omega) (by omega)]; exact u

theorem Packet.far (s : Size a c) (f : Packet a c r b P)
    (d : r<c-2) (g : ¬P (a+r)) (b : 2*a≤z) (u : z<3*a) (p : P z) :
    z<2*a+r ∨ 2*a+k a c+r≤z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases w : z<2*a+k a c
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le b
    have := (f.lowC _ (by omega)).mp p; omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+k a c≤z by omega)
  have := f.highC _ (by omega) p _ d g; omega

theorem Second.cZero (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Second a c y r b P) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  have n := (f.counts s).2
  have e := f.evenC
  have p : P (2*a+(r-1)) := (f.lowC _ (by omega)).mpr (by omega)
  let Q := duo a c P (2*a) (2*a+(r-1))
  have f' : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have b : ∀ z, Q z → z<3*a := by
    intro z p; have := f.roof _ p.1.1; have := p.1.2; unfold D at this; omega
  have o : ∀ z, Q z → 2*a≤z → z<2*a+r ∨ 2*a+k a c+r≤z :=
    fun z p j => f.toPacket.far s (by omega) f.first j (b z p) p.1.1
  have eq : above a Q=above a P := popEq (fun z j u =>
    duoSame (by omega) (by omega) (by omega) (by omega))
  have same : ∀ z, 2*a<z → z<2*a+(r-1) → Q z :=
    fun z j u => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      exact (f.lowC _ (by omega)).mpr (by omega))
  apply Hall.done (survives p (by omega) (by omega))
  apply Hall.band s ll hl (m:=r) (by omega) (P:=Q)
  refine ⟨⟨⟨f',b,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.prefixB 0 (by omega)),fun t => t.1.2 (.inl rfl)⟩,by omega,?_⟩,?_,o⟩
  · have t : T a Q a + 2 = T a P a :=
      duoCount ((f.lowC 0 (by omega)).mpr (by omega)) p (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) c
    have j : Hall.L a c P=r := by
      unfold Hall.L
      rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
        popfull (by intro z l v; obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l; exact (f.lowC _ (by omega)).mpr (by omega)),
        pop0 (l:=2*a+r) (by
          intro z l v p; obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
          have := (f.lowC _ (by omega)).mp p; omega)]
      omega
    have g : Hall.F a c P%2=0 := e
    rw [Hall.counts s P,j] at t; omega
  refine ⟨fun i => i-1,?_⟩
  intro i j u p e; dsimp only
  exact ⟨by omega,by omega,same _ (by omega) (by omega),by intros; omega⟩

theorem Second.afterOne (s : Size a c) (ol : OriginLaw a c)
    (f : Second a c y r b P) (d : 2<y) : won a c (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  have b : P a := f.prefixB 0 (by omega)
  have n := (f.counts s).2
  let Q := duo a c P (a+1) a
  have v : above a Q+2=above a P :=
    duoCount (f.prefixB 1 (by omega)) b (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
  have roof : ∀ z, Q z → z<3*a := by
    intro z p; have := p.2; unfold D at this; omega
  have fr : Hall.F a c Q = far a c P := by
    apply popEq
    intro z l u
    unfold Q; rw [duoEq]
    refine ⟨And.left,fun p => ⟨p,?_⟩⟩
    have := f.toPacket.far s (by omega) f.first (by omega) u p; unfold D; omega
  have w : Q (a+(y-2)) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1
  obtain ⟨z,l,u,p,t⟩ := popMin (show pop Q a (a+y)≠0 from fun e => popVoid e (by omega) (by omega) w)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have j : 2≤i := by have e := p.1.2; have g := p.2; unfold D at e g; omega
  apply Hall.done (survives b (by omega) (by omega))
  apply ol.far (P:=Q) (b:=i) (duoFrame f.toFrame (by omega) (by omega)) roof _
    (by omega) (by rw [fr]; exact f.evenC) ⟨p,fun y u => t _ (by omega) (by omega)⟩
  · by_cases h : i%2=0
    · exact h
    have e := f.alignedB s (a+(i-1)) (by omega) (by omega) (by omega)
    rw [show a+(i-1)+1=a+i by omega] at e
    exact False.elim (t (a+(i-1)) (by omega) (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (e.mpr p.1.1)))
  intro z p l
  have := p.2; unfold D at this; omega
theorem Second.toCore (s : Size a c) (f : Second a c y r b P)
    (b : a+2≤i) (l : i<a+(c-2)) (p : P i) (q : P j)
    (e : j=a+2*(c-1) ∨ (i=a+(c-3) ∨ (∀ z,2*a+k a c≤z → z<3*a → P z → D a c j z)) ∧ a+(c-2)<j ∧ j<2*a-1 ∧ (∀ z, 3*a≤z → P z → D a c j z))
    (w : 2≤x) (v : x≤y) (o : x%2=0) (k' : a+x≤i) (u : min r (i-a)≤x)
    (n : min r (i-a)%2=0) (d : a+x=i ∨ ¬P (a+x)) :
    Core a c x (min r (i-a)) (c-2) (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  have low := f.counts s
  have total : above a (duo a c P i j)+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have count : U a (duo a c P i j) (c-2)+1=U a P (c-2) :=
    popDrop (by omega) l p (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have last : duo a c P i j (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high _ (by omega) (by omega))
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),w,by omega,o,u,n,by omega,?_,
      ((f.alignedB s).sub (Nat.le_refl _) (by omega) rfl).byEq (by omega)
        (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩,
    by omega,by omega,by omega,last,by omega,
    popSingle (by omega) (by omega) last (by intros;omega),?_⟩
  · intro g; exact d.elim (fun r => g.1.2 (.inl r.symm)) (fun h => h g.1.1)
  · intro z l
    rw [duoEq]
    by_cases edge : z<2*a+k a c
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [f.lowC _ (by omega)]; unfold D; omega
    apply iff_of_false _ (by omega)
    rintro ⟨p,w,q⟩
    have :=f.roof z p
    rcases e with e|⟨m,lj,uj,d⟩
    · unfold D at q;omega
    by_cases h : 3*a≤z
    · exact q (d _ h p)
    rcases m with m|m
    · unfold D at w q;omega
    exact q (m _ (by omega) (by omega) p)
  have g := f.stock.count (i:=x) s (by omega)
  by_cases d : j<a+k a c+x
  · unfold H; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    unfold H at g; omega
  have rd : H a c (duo a c P i j) x+1=H a c P x :=
    popDrop (by omega) (by omega) q (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  omega
theorem Second.lowMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ol : OriginLaw a c) (f : Second a c y r b P)
    (l : a≤z) (v : z<a+(c-2)) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR; have := f.stock.stop; have := f.limit; have := f.stock.odd
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  by_cases b : i=0
  · subst i
    apply Or.inl
    apply oddZero s ll f.toFrame p (t:=2) (by omega) (by omega)
    · exact ((f.alignedB s).sub (Nat.le_refl _) (by omega) rfl).even (by omega)
    · rw [f.stock.count s (by omega)]; omega
    exact ⟨1,by omega,⟨survives (f.prefixB 1 (by omega)) (by omega) (by omega),
      fun t w p => p.2 (.inl (by omega))⟩,rfl⟩
  by_cases d : i=y-1 ∧ r=y
  · exact f.special s d.2 (.inl (by omega))
  by_cases j : i=1
  · subst i; exact .inl (f.afterOne s ol (by omega))
  by_cases e : i<r ∧ i%2=1
  · have q := f.prefixB (i-1) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      (.inr ⟨_,_,_,f.shorter s (by omega) (by omega) (by omega) (by omega)⟩)
  have q := f.stock.high (a+2*(c-1)) (by omega) (by omega)
  apply Or.inl; apply Hall.done (survives q (by omega) (by omega))
  apply anchor s ll hl hh
  apply f.toCore s (x:=min r i) (by omega) (by omega) p q (.inl rfl)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases t : i≤r
  · exact .inl (by omega)
  exact .inr (by rw [show min r i=r by omega]; exact f.first)

#print axioms Second.lowMove
end
end NearPass.Hinge.Parcel
