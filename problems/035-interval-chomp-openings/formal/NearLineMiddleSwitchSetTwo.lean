import NearLineMiddleSwitchOther
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem Dual.lowMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ol : OriginLaw a c) (f : Dual a c y r P)
    (l : a≤z) (v : z<a+(c-2)) (p : P z) :
    Hall.Answer a c (Forms a c) (cut a c P z) := by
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
  · obtain ⟨t,b,w,e⟩:=f.strip
    rcases b with ⟨_,_⟩|⟨_,m,h⟩
    · omega
    exact f.pivot s d.2 m h w e (.inl (by omega))
  by_cases j : i=1
  · subst i; exact .inl (f.afterOne s ol (by omega))
  by_cases e : i<r ∧ i%2=1
  · exact f.reply s (by omega) (by omega) (by omega) (by omega) p
  have q := f.stock.high (z:=a+2*(c-1)) s (by omega) (by omega)
  apply Or.inl; apply Hall.done (survives q (by omega) (by omega))
  apply anchor s ll hl hh
  apply f.toCore s (x:=min r i) (by omega) (by omega) p q (.inl rfl)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases t : i≤r
  · exact .inl (by omega)
  exact .inr (by rw [show min r i=r by omega]; exact f.first)

theorem Dual.answer (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ol : OriginLaw a c) (f : Dual a c y r P)
    (l : a≤z) (p : P z) : Hall.Answer a c (Forms a c) (cut a c P z) := by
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
  obtain ⟨t,b,w,e⟩:=f.strip
  by_cases d : z<3*a+t
  · exact f.outer s b w e (by omega) d p
  have u:=f.roof _ p
  have g : z=3*a+t := by
    apply Classical.byContradiction; intro n
    exact e _ (by omega) u p
  rcases b with h|⟨r,m,t'⟩
  · omega
  exact f.pivot s r m t' w e (.inr g)

#print axioms Dual.answer
end
end NearPass.Switch
