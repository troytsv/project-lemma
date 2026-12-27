import NearLineMiddleSwitchRailOdd
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem Flat.lowPos (s : Size a c) (ll : LowLaw a c)
    (f : Flat a c y r P) (j : 2*a<z) (w : z<2*a+r) (p : P z) :
    won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  have u := (f.counts s).1
  have n : T a (cut a c P z) (c-2)+1=T a P (c-2) :=
    dPop (by omega) (by omega) (by omega) p
  have eq : T a P (c-2)=r := by
    unfold T; rw [f.count s (by omega) (by omega)]; omega
  apply oneTest (t:=c-2) s ll (f.toFrame.keep (by omega))
    (survives ((f.lowC 0 (by omega)).mpr (by omega)) (by omega) (by omega))
    (survives (f.stock.high s (by omega) (by omega)) (by omega) (by omega))
    (by omega) _ (by omega)
  · unfold H; rw [cPop (by omega) (by omega)]
    have n := f.stock.count (i:=c-2) s (by omega)
    unfold H at n; omega
  unfold U; rw [cPop (by omega) (by omega)]; exact u

theorem Flat.cZero (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Flat a c y r P) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  have n := (f.counts s).2
  have e := f.evenC
  have p : P (2*a+(r-1)) := (f.lowC _ (by omega)).mpr (by omega)
  let Q := duo a c P (2*a) (2*a+(r-1))
  have f' : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have b : ∀ z, Q z → z<3*a := by
    intro z p; have := f.roof _ p.1.1; have := p.1.2; unfold D at this; omega
  have o : ∀ z, Q z → 2*a≤z → z<2*a+r ∨ 2*a+k a c+r≤z :=
    fun z p j => f.far s (by omega) j (b z p) p.1.1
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

theorem Flat.afterOne (s : Size a c) (ol : OriginLaw a c)
    (f : Flat a c y r P) (d : 2<y) : won a c (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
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
    have := f.far s (by omega) (by omega) u p; unfold D; omega
  have w : Q (a+(y-1)) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre
  obtain ⟨z,l,u,p,t⟩ := popMin (show pop Q a (a+y)≠0 from fun e => popVoid e (by omega) (by omega) w)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have j : 2≤i := by have e := p.1.2; have g := p.2; unfold D at e g; omega
  apply Hall.done (survives b (by omega) (by omega))
  apply ol.far (P:=Q) (b:=i) (duoFrame f.toFrame (by omega) (by omega)) roof _
    (by omega) (by rw [fr]; exact f.evenC) ⟨p,fun y u => t _ (by omega) (by omega)⟩
  · by_cases h : i%2=0
    · exact h
    have e := f.aligned (a+(i-1)) (by omega) (by omega) (by omega)
    rw [show a+(i-1)+1=a+i by omega] at e
    exact False.elim (t (a+(i-1)) (by omega) (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (e.mpr p.1.1)))
  intro z p l
  have := p.2; unfold D at this; omega

#print axioms Flat.afterOne
end
end NearPass.Switch.Rails
