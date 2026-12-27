import NearLineEdgeHingePen
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000


theorem wingOther {I : Mark} (s : Size a c) (ll : LowLaw a c) (hh : HallLaw a c)
    (pl : ProtectedLaw a c) (ol : OriginLaw a c) (tl : TwoRowsLaw a c) (h : One a c x e P)
    (l : a≤z) (p : P z)
    (low : ∀ i, 0<i → i<c-2 → z=a+i → pop P (2*a) (2*a+i)%2=0 →
      Hall.Answer a c I (cut a c P z))
    (high : 2*a<z → Hall.Answer a c I (cut a c P z)) :
    Hall.Answer a c I (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top;have :=h.low;have :=h.odd;have :=h.stock.stop;have :=h.stock.odd;have :=h.light.2.1
  by_cases g : z=a
  · subst z; exact .inl (h.zeroMove s ll)
  by_cases b : z<a+(c-2)
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    by_cases e : pop P (2*a) (2*a+i)%2=0
    · exact low i (by omega) (by omega) rfl e
    exact .inl (lowAttack s ll h.toFrame h.stock (h.origin s) ((h.counts s).1) (by omega) b p
      (by rw [show a+i+a=2*a+i by omega]; omega))
  by_cases j : z≤2*a-3
  · exact .inl (h.middle s pl (by omega) j p)
  by_cases u : z=2*a-2
  · subst z; exact .inl (h.pen s ll tl)
  by_cases v : z=2*a-1
  · subst z; exact .inl (h.last s ol)
  by_cases w : z=2*a
  · subst z; exact .inl (h.cZero s hh)
  exact high (by omega)

theorem One.answer (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (tl : TwoRowsLaw a c) (op : OddPuncture a c) (pl : ProtectedLaw a c) (ol : OriginLaw a c)
    (f : One a c h b P) (l : a≤z) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd;have :=f.stock.odd;have :=f.stock.stop
  apply wingOther s ll hh pl ol tl f l p
  · rintro i b v rfl o
    rw [f.toPacket.count s (by omega) (by omega)] at o
    rcases f.domino.punch (i:=3*a+i) (by omega) (by omega) (by omega) with ⟨g,t⟩|g
    · rw [show 3*a+i-1=3*a+(i-1) by omega] at g
      exact .inr ⟨_,⟨g,by unfold D; omega⟩,
        .inr ⟨_,_,_,f.change s (by omega) (by omega) (by omega) g t⟩⟩
    rw [show 3*a+i-1=3*a+(i-1) by omega] at g
    have q := f.prefixB (i-1) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      (.inl ⟨_,_,f.shorter s (by omega) (by omega) (by omega) g⟩)
  intro j
  by_cases v : z<2*a+k a c
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have v := (f.lowC _ (by omega)).mp p
    by_cases e : i%2=0
    · exact .inl (fun q=>f.toFirst.evenPuncture s ll hl (by omega) v e ⟨p,q⟩)
    exact .inl (fun q=>op f.toFirst (by omega) v (by omega) ⟨p,q⟩)
  have d := f.roof _ p
  by_cases b : z<3*a
  · obtain ⟨i,j,⟨g,l,u,p,q,_⟩,m⟩ := arrange p (by omega) b f.evenC
    apply again p q (by omega) (by omega) (by omega) m
    exact .inl ⟨h,_,(f.toPacket.out s (by omega) g l (by omega) p q (.inl u)).one f.low f.top f.odd
      (f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))
      (f.domino.copy (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))⟩
  obtain ⟨i,g,l,p,q,m,r⟩ := f.domino.partner (by omega) (by omega) d p
  apply again p q (by omega) (by omega) (by omega) m
  exact .inl ⟨h,_,(f.toPacket.out s (by omega) (by omega) (by omega) l p q (.inr g)).one f.low f.top f.odd
    (f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))
    (r _ (fun z j w => duoBefore (by omega) (by omega)))⟩

theorem family (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (tl : TwoRowsLaw a c) (op : OddPuncture a c) (pl : ProtectedLaw a c)
    (ol : OriginLaw a c) (g : Family a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Family a c) _ g
  rintro Q (⟨h,b,f⟩|⟨y,r,b,f⟩)
  · have := f.top; have :=f.stock.stop
    exact ⟨fun z p => by have := f.roof z p; omega,
      Stock.noAttack s ll hl f.toFrame (f.zero s) f.stock (.inl (f.counts s).1),
      fun _ j r => f.answer s ll hl hh tl op pl ol j r⟩
  have := f.top; have := f.le; have := f.low; have := f.evenR; have := f.even
  have n : T a Q (c-2)%2=0 := by
    unfold T; rw [f.toPacket.count s (by omega) (by omega)]; omega
  exact ⟨fun z p => by have := f.roof z p; omega,
    Stock.noAttack s ll hl f.toFrame (f.prefixB 0 (by omega)) f.stock (.inr n),
    fun _ j r => f.answer s ll hl hh tl ol j r⟩

#print axioms family
end
end NearPass.Hinge.Parcel
