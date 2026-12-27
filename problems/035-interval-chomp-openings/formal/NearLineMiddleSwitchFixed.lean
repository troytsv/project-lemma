import NearLineMiddleSwitchSets
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem One.toWing (s : Size a c) (f : One a c h P) : Wing a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  refine ⟨f.toFrame,f.prefixB 0 (by omega),?_,f.stock,
    (f.lowC 0 (by omega)).mpr (by omega),?_,?_,?_,fun z p => by have := f.roof _ p; omega⟩
  · intro i l v o
    by_cases t : a+h≤i
    · exact f.shifted _ t v (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    rw [Nat.add_assoc]
    exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))
  · intro i l v o
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc,f.lowC _ (by omega),f.lowC _ (by omega)]; omega
  · intro i l v p; have := (f.lowC _ v).mp p; omega
  intro i j l p u q
  have := (f.lowC i (by omega)).mp p; have := (f.highC j u q).1; omega

theorem One.cMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (f : One a c h P) (l : 0<i) (v : i<h) :
    won a c (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  obtain ⟨z,d⟩ : ∃ z, i=1 ∧ z=a+k a c+2 ∨ 1<i ∧ z=a+2*(c-1) := by
    by_cases w : i=1
    · exact ⟨_,.inl ⟨w,rfl⟩⟩
    exact ⟨_,.inr ⟨by omega,rfl⟩⟩
  have q := f.stock.high (z:=z) s (by omega) (by omega)
  apply Hall.done (survives q (by omega) (by omega))
  apply punct (h:=h) (l:=i) (z:=z) s ll hl hh sl pl
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,f.top,f.odd,l,v,d,
    fun j b => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ b),
    (f.toWing s).bp.byEq (by omega) (fun y g t => duoSame (by omega) (by omega) (by omega) (by omega)),
    ⟨P,f.stock,?_⟩,?_⟩
  · intro y b w; change duo a c P (2*a+i) z y ↔ _
    rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _ => by omega)
  intro y b; change duo a c P (2*a+i) z y ↔ _
  rw [duoEq]
  by_cases g : y<2*a+k a c
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [f.lowC _ (by omega)]; unfold D; omega
  apply iff_of_false _ (by omega)
  rintro ⟨p,_,t⟩
  have := f.roof y p; unfold D at t
  by_cases j : 3*a≤y
  · omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+k a c≤y by omega)
  have := (f.highC _ (by omega) p).1; omega

theorem Dual.alignedB (s : Size a c) (f : Dual a c y r P) :
    pairs P a (a+y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  intro i b v o
  by_cases j : i=a
  · subst i; exact iff_of_true (f.prefixB 0 (by omega)) (f.prefixB 1 (by omega))
  by_cases e : i=a+(y-2)
  · subst i
    rw [show a+(y-2)+1=a+(y-1) by omega]
    exact iff_of_true f.pre.1 f.pre.2
  exact f.aligned _ (by omega) (by omega) (by omega)

theorem Dual.counts (s : Size a c) (f : Dual a c y r P) :
    U a P (c-2)%2=1 ∧ above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have n := (f.alignedB s).even (by omega)
  have e := f.shifted.even (by omega)
  have g : pop P a (a+(c-3))%2=0 := by
    rw [Gap.add _ (j:=a+(y+1)) (by omega) (by omega),
      Gap.add _ (r:=a+(y+1)) (j:=a+y) (by omega) (by omega),
      pop0 (l:=a+y) (by intro t j v; rw [show t=a+y by omega]; exact f.gap)]
    omega
  unfold U above; constructor
  · rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
      popfull (l:=a+(c-3)) (fun z j r => by rw [show z=a+(c-3) by omega]; exact f.stock.edge s)]
    omega
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega)]
  have := f.stock.even s
  omega

theorem Dual.lowOdd (s : Size a c) (f : Dual a c y r P)
    (l : y<i) (v : i≤c-2) (w : U a P i%2=1) : i%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  by_cases e : i%2=0
  · exact e
  have n := (f.alignedB s).even (by omega)
  have d : pop P (a+(y+1)) (a+i)%2=0 :=
    (f.shifted.sub (Nat.le_refl _) (by omega) rfl).even (by omega)
  unfold U at w
  rw [Gap.add _ (j:=a+(y+1)) (by omega) (by omega),
    Gap.add _ (r:=a+(y+1)) (j:=a+y) (by omega) (by omega),
    pop0 (l:=a+y) (by intro t j v; rw [show t=a+y by omega]; exact f.gap)] at w
  omega

theorem Dual.lowPos (s : Size a c) (ll : LowLaw a c)
    (f : Dual a c y r P) (j : 2*a<z) (w : z<2*a+r) (p : P z) :
    won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have u := (f.counts s).1
  have n : T a (cut a c P z) (c-2)+1=T a P (c-2) :=
    dPop (by omega) (by omega) (by omega) p
  have eq : T a P (c-2)=r := by
    unfold T; rw [f.toPacket.count s (by omega) (by omega)]; omega
  apply oneTest (t:=c-2) s ll (f.toFrame.keep (by omega))
    (survives ((f.lowC 0 (by omega)).mpr (by omega)) (by omega) (by omega))
    (survives (f.stock.high s (by omega) (by omega)) (by omega) (by omega))
    (by omega) _ (by omega)
  · unfold H; rw [cPop (by omega) (by omega)]
    have n := f.stock.count (i:=c-2) s (by omega)
    unfold H at n; omega
  unfold U; rw [cPop (by omega) (by omega)]; exact u

theorem Dual.cZero (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Dual a c y r P) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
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

theorem Dual.afterOne (s : Size a c) (ol : OriginLaw a c)
    (f : Dual a c y r P) (d : 2<y) : won a c (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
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
theorem Dual.toCore (s : Size a c) (f : Dual a c y r P)
    (b : a+2≤i) (l : i<a+(c-2)) (p : P i) (q : P j)
    (e : j=a+2*(c-1) ∨ i=a+(c-3) ∧ a+k a c≤j ∧ j<2*a-1)
    (w : 2≤x) (v : x≤y) (o : x%2=0) (k' : a+x≤i) (u : min r (i-a)≤x)
    (n : min r (i-a)%2=0) (d : a+x=i ∨ ¬P (a+x)) :
    Core a c x (min r (i-a)) (c-2) (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have low := f.counts s
  have total : above a (duo a c P i j)+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have count : U a (duo a c P i j) (c-2)+1=U a P (c-2) :=
    popDrop (by omega) l p (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have last : duo a c P i j (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high s (by omega) (by omega))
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
    exact iff_of_false (fun ⟨p,w,q⟩ => by have := f.roof z p; unfold D at w q; omega) (by omega)
  have g := f.stock.count (i:=x) s (by omega)
  by_cases d : j<a+k a c+x
  · unfold H; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    unfold H at g; omega
  have rd : H a c (duo a c P i j) x+1=H a c P x :=
    popDrop (by omega) (by omega) q (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  omega

theorem Dual.toSep (s : Size a c) (f : Dual a c y r P)
    (l : a+(c-2)≤i) (v : i<a+k a c) (p : P i) :
    Separate a c y r (duo a c P i (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have q := f.stock.high (z:=2*a-1) s (by omega) (by omega)
  have n := (f.counts s).2
  have total : above a (duo a c P i (2*a-1))+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have eq : ∀ t, t≤c-2 → H a c (duo a c P i (2*a-1)) t+1=c-1-t := by
    intro t g
    rw [←f.stock.count s g]
    exact popDrop (by omega) (by omega) q (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),by omega,f.top,f.even,f.le,f.evenR,
    by omega,fun p => f.gap p.1.1,(f.alignedB s).byEq (by omega)
      (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩,
    fun p => p.2 (.inl rfl),⟨y,by omega,by omega,by have := eq y (by omega); omega⟩,?_⟩
  · intro z l
    rw [duoEq]
    by_cases edge : z<2*a+k a c
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [f.lowC _ (by omega)]; unfold D; omega
    exact iff_of_false (fun ⟨p,w,q⟩ => by have := f.roof z p; unfold D at w q; omega) (by omega)
  intro t b d o
  unfold U at o
  rw [popEq (Q:=P) (fun z j r => duoSame (by omega) (by omega) (by omega) (by omega))] at o
  have := f.lowOdd s b d o
  have := eq t d; omega

theorem Dual.highMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Dual a c y r P)
    (l : a+(c-2)≤i) (v : i<2*a) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  by_cases b : i=2*a-1
  · subst i
    have q := f.stock.high (z:=a+2*(c-1)) s (by omega) (by omega)
    have g := separated s ll hl hh (f.toSep s (by omega) (by omega) q)
    rw [swapped] at g
    exact Hall.done (survives q (by omega) (by omega)) g
  by_cases d : i<a+k a c
  · exact Hall.done (survives (f.stock.high s (by omega) (by omega)) (by omega) (by omega))
      (separated s ll hl hh (f.toSep s l d p))
  have q := f.stock.edge s
  have g := anchor s ll hl hh (f.toCore s (x:=y) (by omega) (by omega) q p
    (.inr ⟨rfl,by omega,by omega⟩) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (.inr f.gap))
  rw [swapped] at g
  exact Hall.done (survives q (by omega) (by omega)) g

#print axioms Dual.highMove
end
end NearPass.Switch
