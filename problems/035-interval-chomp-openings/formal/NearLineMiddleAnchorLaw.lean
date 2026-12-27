import NearLineMiddleAnchorExtTwo
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Spine.Law.restrict (s : Size a c) (h : Spine.Law a c) : PacketFamily a c := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  constructor
  · intro Q t f
    have := f.low; have := f.top; have := f.odd
    apply h.first (h:=t)
    refine ⟨f.toFrame,f.low,by omega,f.odd,.inl f.high,f.prefixB,f.lowC,?_,f.evenC,f.roof,
      f.shifted,⟨3*a+(t-1),by omega,by omega,by omega,f.pairsD,f.blank,?_⟩⟩
    · intro i j p; exact ⟨f.highC i j p t (by omega) f.gap,f.highC i j p⟩
    intro i b v; omega
  intro Q y r f
  exact h.second ⟨f.toFrame,f.low,f.le,f.top,f.even,f.evenR,.inl f.high,f.prefixB,
    f.lowC,f.highC,f.evenC,f.roof,f.gap,f.first,f.aligned,f.pre,f.shifted,f.strip,f.tail⟩

theorem packetFamily (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (ol : OriginLaw a c) : PacketFamily a c :=
  (Spine.packetFamily s ll hl hh sl pl ol).restrict s

#print axioms packetFamily

theorem initial (s : Size a c) (f : Frame a c P) (l : 2≤y)
    (v : y<c-2) (o : y%2=0) (b : ∀ t, a≤t → t<2*a → P t)
    (w : ∀ t, 2*a≤t → t<3*a → (P t ↔ t≠3*a-2))
    (j : ∀ t, 3*a≤t → t<3*a+y → P t) :
    Second a c y y (duo a c P (a+y) (3*a+(y-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q := duo a c P (a+y) (3*a+(y-1))
  have B : ∀ i, i<a → (Q (a+i) ↔ i≠y) := by
    intro i t
    unfold Q; rw [duoBefore (by omega) (by omega)]
    exact ⟨fun d => by omega, fun d => ⟨b _ (by omega) (by omega),by omega,by omega⟩⟩
  have D0 : ∀ i, 3*a≤i → i<3*a+(y-1) → Q i := by
    intro i u r
    unfold Q; rw [duoEq]; exact ⟨j i u (by omega),by unfold D; omega⟩
  have gap := fun d => (B y (by omega)).mp d rfl
  change Second a c y y Q
  refine ⟨⟨duoFrame f (by omega) (by omega),fun i l r => (B i r).mpr (by omega),
    fun i l => (B _ (by omega)).mpr (by omega),?_,?_,?_,
    fun z p => by have := p.1.2; unfold D at this; omega⟩,
    l,by omega,v,o,o,gap,gap,?_,
    ⟨(B _ (by omega)).mpr (by omega),(B _ (by omega)).mpr (by omega)⟩,
    ?_,?_,fun _ => ⟨D0 _ (by omega) (by omega),fun p => p.2 (.inl rfl)⟩⟩
  · intro i u; unfold Q; rw [duoEq,w _ (by omega) (by omega)]; unfold D; omega
  · intro i u p j v n
    have := p.1.2; unfold D at this
    have : j=y := Classical.byContradiction (fun t => n ((B j (by omega)).mpr t))
    omega
  · have e : pop Q (2*a+k a c+y) (3*a)+1=3*a-(2*a+k a c+y) :=
      Spine.missingCount (i:=3*a-2) (by omega) (by omega) (by
        intro z v l; unfold Q; rw [duoEq,w _ (by omega) l]; unfold D; omega)
    unfold far; rw [Gap.add _ (j:=2*a+k a c+y) (by omega) (by omega),
      pop0 (l:=2*a+k a c) (by intro z j t p; have := p.1.2; unfold D at this; omega)]
    omega
  · intro i l u e
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    rw [Nat.add_assoc,B _ (by omega),B _ (by omega)]; omega
  · intro i l u e
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    rw [Nat.add_assoc,B _ (by omega),B _ (by omega)]; omega
  intro i l u e
  exact iff_of_true (D0 _ l (by omega)) (D0 _ (by omega) (by omega))

theorem packetLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (ol : OriginLaw a c) : PacketLaw a c := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  intro P y f l v o b w j
  exact ⟨⟨j _ (by omega) (by omega),by unfold D; omega⟩,
    (packetFamily s ll hl hh sl pl ol).second (initial s f l v o b w j)⟩

#print axioms packetLaw

end
end NearPass.Anchor
