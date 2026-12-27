import NearLineMiddleAnchorGapRestAll
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Rest.move (s : Size a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Rest a c r P) (p : P (a+i)) (d : 0<i) (u : i<a) :
    Answer a c (Rest a c r) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  have := f.eb;have := f.high
  let Q := cut a c P (a+i)
  let R := cut a c Q (2*a)
  have v : Q (2*a) := survives f.origin (by omega) (by omega)
  have v0 : Q a := survives (f.baseB 0 (by omega)) (by omega) (by omega)
  have eb : above a Q+1=above a P := dPop (by omega) (by omega) (by omega) p
  have e : above a R=above a Q := cPop (by omega) (.inr (by omega))
  have l : L a c R+1=L a c Q := dPop (by omega) (by omega) (by omega) v
  have h : F a c R=F a c Q := cPop (by omega) (.inl (by omega))
  have b : Rows a c R := ⟨duoFrame f.toFrame (by omega) (by omega),fun z q=>f.roof z q.1.1,
    survives v0 (by omega) (by omega),fun p=>p.2 (.inl rfl)⟩
  have emp : ∀ j,j<3 → ¬R (2*a+j) := by
    intro j v q;have := q.2;unfold D at this;exact f.start _ (by omega) (by omega) q.1.1
  have copy : ∀ z,2*a+3≤z → z<2*a+k a c → (R z ↔ P z ∧ z<2*a+i) := by
    intro z j w;unfold R Q;change duo a c P (a+i) (2*a) z ↔ _
    rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  by_cases j : L a c Q%2=1
  · left
    by_cases y : F a c Q%2=0
    · apply done v
      apply (tl b).mpr
      have ne : pop R (2*a+3) (2*a+k a c)%2=0 := by
        unfold L at l j
        rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),pop0 (r:=2*a+3) (by
          intro z j v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j;exact emp _ (by omega))] at l
        omega
      exact (f.wave.transfer s copy ne (fun q=>f.wave.zero q.1.1)
        ((f.wave.hit s d u y).byEq (by omega) (fun z j v=>
          ⟨And.left,fun q=>survives q (by omega) (by omega)⟩))).valid s emp (by omega)
    by_cases small : i≤2
    · apply ol.even (P:=Q) ⟨f.toFrame.keep (by omega),v0,fun p=>f.absent p.1,v,
        fun z p=>f.roof _ p.1,?_⟩ (by omega)
      intro z g n
      have := g.2;unfold D at this
      by_cases t : z=2*a+1
      · exact False.elim (f.start 1 (by omega) (by omega) (t ▸ g.1))
      omega
    exact clearToOdd (P:=Q) s ol (f.toFrame.keep (by omega)) v0 v (fun z p=>f.roof _ p.1)
      (by omega) (fun p=>f.absent p.1) (by omega)
      (survives (f.baseB 1 (by omega)) (by omega) (by omega))
      (survives (f.baseB 2 (by omega)) (by omega) (by omega))
      (by intro j t;by_cases k : j=0
          · subst j;exact False.elim (f.wave.zero t.2.1)
          omega)
  have m : i≤k a c := by
    by_cases v : i≤k a c
    · exact v
    have q : L a c Q=L a c P := cPop (by omega) (.inl (by omega))
    have := f.near s;omega
  obtain ⟨v',v'',_⟩ := (clip s d m p).counts' s
  change L a c Q=T a P i at v'
  change F a c Q=V a c P i at v''
  by_cases y : F a c Q%2=0
  · exact f.back s p d m (by omega) y
  obtain ⟨j,t,o⟩ := f.wave.flank s emp copy (by omega) (f.wave.fs s d (by omega)).1
  exact .inl (done v ((tl b).mpr (Two.oddMin (by omega) (by rw [counts s];omega) t o)))

theorem rest (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (g : Rest a c r P) :
    Loss a c off P := by
  apply solve (Rest a c r) _ g
  intro Q f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  have := f.eb;have := f.high
  have z : Q a := f.baseB 0 (by omega)
  refine ⟨fun z p=>by have := f.roof z p;omega,
    LowC.aQuiet s ll hl f.toFrame z (fun _ _ _ q=>False.elim (f.absent q)),?_⟩
  intro i b p
  by_cases t : 2*a<i
  · exact f.pair s p t
  by_cases h : i=2*a
  · subst i;left
    have n : above a (cut a c Q (2*a))=above a Q := cPop (by omega) (.inr (by omega))
    have e : F a c (cut a c Q (2*a))=F a c Q := cPop (by omega) (.inl (by omega))
    have := f.wave.fe s
    intro loss
    rcases (tl ⟨f.toFrame.keep (by omega),fun z q => f.roof z q.1,
      survives z (by omega) (by omega),fun p => p.2 (.inl rfl)⟩).mp loss with z|⟨_,_,_,_⟩
    · have := z.evenB;omega
    omega
  by_cases h : i=a
  · subst i;left
    have w : U a Q 2%2=0 := by
      unfold U;rw [popfull (by
        intro z j v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j;exact f.baseB _ (by omega))];omega
    exact oddZero s ll f.toFrame z (by omega) (by omega) w f.high
      ⟨1,by omega,⟨survives (f.baseB 1 (by omega)) (by omega) (by omega),
        fun i j p=>p.2 (.inl (by omega))⟩,rfl⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
  exact f.move s tl ol p (by omega) (by omega)

#print axioms rest

end
end NearPass.Anchor.Gap
