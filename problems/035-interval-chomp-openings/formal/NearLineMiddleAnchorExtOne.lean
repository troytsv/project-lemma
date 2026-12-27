import NearLineMiddleAnchorExtFirst
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem Packet.count (s : Size a c) (f : Packet a c r P)
    (_d : r≤c-3) (b : i≤c-2) :
    pop P (2*a) (2*a+i)=min r i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rw [Gap.add _ (j:=2*a+min r i) (by omega) (by omega),
    popfull (by intro z l v; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l; exact (f.lowC _ (by omega)).mpr (by omega)),
    pop0 (l:=2*a+min r i) (by
      intro z l v p
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      have := (f.lowC _ (by omega)).mp p; omega)]
  omega

theorem First.answer (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c) (ol : OriginLaw a c)
    (f : First a c h P) (l : a≤z) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  apply wingOther s ll hh pl ol (f.toWing s) l p
  · rintro i b v rfl o
    rw [f.toPacket.count s f.top (by omega)] at o
    rcases f.domino.punch (i:=3*a+i) (by omega) (by omega) (by omega) with ⟨g,t⟩|g
    · rw [show 3*a+i-1=3*a+(i-1) by omega] at g
      exact .inr ⟨_,⟨g,by unfold D; omega⟩,
        .inr ⟨_,_,f.change s (by omega) (by omega) (by omega) g t⟩⟩
    rw [show 3*a+i-1=3*a+(i-1) by omega] at g
    have q := f.prefixB (i-1) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      (.inl ⟨_,f.shorter s (by omega) (by omega) (by omega) g⟩)
  intro j
  by_cases v : z<2*a+k a c
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact .inl (f.cMove s ll hl hh sl pl (by omega) ((f.lowC _ (by omega)).mp p))
  have d := f.roof _ p
  by_cases b : z<3*a
  · obtain ⟨i,j,⟨g,l,u,p,q,_⟩,m⟩ := arrange p (by omega) b f.evenC
    apply again p q (by omega) (by omega) (by omega) m
    exact .inl ⟨h,(f.toPacket.out s f.top g l (by omega) p q (.inl u)).one f.low f.top f.odd
      (f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))
      (f.domino.copy (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))⟩
  obtain ⟨i,g,l,p,q,m,r⟩ := f.domino.partner (by omega) (by omega) d p
  apply again p q (by omega) (by omega) (by omega) m
  exact .inl ⟨h,(f.toPacket.out s f.top (by omega) (by omega) l p q (.inr g)).one f.low f.top f.odd
    (f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))
    (r _ (fun z j w => duoBefore (by omega) (by omega)))⟩

end
end NearPass.Anchor.Spine
