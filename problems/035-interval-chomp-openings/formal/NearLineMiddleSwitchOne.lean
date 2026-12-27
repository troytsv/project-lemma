import NearLineMiddleSwitchStep
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem One.answer (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c) (ol : OriginLaw a c)
    (f : One a c h P) (l : a≤z) (p : P z) :
    Hall.Answer a c (Forms a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  apply wingOther s ll hh pl ol (f.toWing s) l p
  · rintro i b v rfl o
    rw [f.toPacket.count s f.top (by omega)] at o
    rcases f.domino.trim (i:=3*a+(i-1)) (by omega) (by omega) with g|⟨d,_,_,_,_,t,h',g⟩
    case inr =>
      rw [show 3*a+(i-1)-1=3*a+(i-2) by omega] at t h'
      rw [show d=2 by omega] at t
      exact .inr ⟨_,⟨g,by unfold D; omega⟩,
        .inr (.inl ⟨_,_,f.change s (by omega) (by omega) (by omega) h' t⟩)⟩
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
    exact .inl ⟨h,makeOne (f.toPacket.out s f.top g l (by omega) p q (.inl u)) f.low f.top f.odd
      (f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))
      (f.domino.byEq (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega))) (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))⟩
  obtain ⟨i,g,l,p,q,m,r⟩ := f.domino.partner (by omega) d p
  apply again p q (by omega) (by omega) (by omega) m
  exact .inl ⟨h,makeOne (f.toPacket.out s f.top (by omega) (by omega) l p q (.inr g)) f.low f.top f.odd
    (f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)))
    (r _ (fun z j w => duoBefore (by omega) (by omega))) (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))⟩

#print axioms One.answer
end
end NearPass.Switch
