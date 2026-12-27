import NearLineMiddleAnchorExtBridge
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem Second.lowMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ol : OriginLaw a c) (f : Second a c y r P)
    (l : a≤z) (v : z<a+(c-2)) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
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
      (.inr ⟨_,_,f.shorter s (by omega) (by omega) (by omega) (by omega)⟩)
  have q := f.stock.high (z:=a+2*(c-1)) s (by omega) (by omega)
  apply Or.inl; apply Hall.done (survives q (by omega) (by omega))
  apply anchor s ll hl hh
  apply f.toCore s (x:=min r i) (by omega) (by omega) p q (.inl rfl)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases t : i≤r
  · exact .inl (by omega)
  exact .inr (by rw [show min r i=r by omega]; exact f.first)

theorem Second.answer (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ol : OriginLaw a c) (f : Second a c y r P)
    (l : a≤z) (p : P z) : Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  by_cases i : z<a+(c-2)
  · exact f.lowMove s ll hl hh ol l i p
  by_cases b : z<2*a
  · exact .inl (f.highMove s ll hl hh (by omega) b p)
  by_cases j : z=2*a
  · subst z; exact .inl (f.cZero s ll hl)
  by_cases e : z<2*a+k a c
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC t (by omega)).mp p
    exact .inl (f.lowPos s ll (by omega) (by omega) p)
  by_cases t : z<3*a+min r (y-2)
  · exact f.outer s (by omega) t p
  have := f.roof z p
  have d : r=y := by omega
  have ne : z≠3*a+(y-1) := fun v => (f.tail d).2 (v ▸ p)
  exact f.special s d (.inr (by omega))

theorem family (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (ol : OriginLaw a c) (g : Family a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Family a c) _ g
  rintro Q (⟨h,f⟩|⟨y,r,f⟩)
  · have := f.top
    exact ⟨fun z p => by have := f.roof z p; omega,
      Stock.noAttack s ll hl f.toFrame (f.toWing s).zero f.stock (.inl ((f.toWing s).low s)),
      fun _ j r => f.answer s ll hl hh sl pl ol j r⟩
  have := f.top; have := f.le; have := f.low; have := f.evenR; have := f.even
  have n : T a Q (c-2)%2=0 := by
    unfold T; rw [f.toPacket.count s (by omega) (by omega)]; omega
  exact ⟨fun z p => by have := f.roof z p; omega,
    Stock.noAttack s ll hl f.toFrame (f.prefixB 0 (by omega)) f.stock (.inr n),
    fun _ j r => f.answer s ll hl hh ol j r⟩

theorem packetFamily (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (ol : OriginLaw a c) : Law a c :=
  ⟨fun f => family s ll hl hh sl pl ol (.inl ⟨_,f⟩),
   fun f => family s ll hl hh sl pl ol (.inr ⟨_,_,f⟩)⟩

#print axioms packetFamily

end
end NearPass.Anchor.Spine
