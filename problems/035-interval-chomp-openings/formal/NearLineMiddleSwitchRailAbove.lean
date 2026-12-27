import NearLineMiddleSwitchRailBelow
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Flat.highMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Flat a c y r P)
    (l : a+(c-2)≤i) (v : i<2*a) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  by_cases d : i<a+k a c
  · exact f.belowK s l d p
  by_cases b : i=2*a-1
  · subst i
    have q := (f.lowC (r-1) (by omega)).mpr (by omega)
    exact Hall.done (survives q (by omega) (by omega))
      (Pen.ret s ll hl (Table.double s) (Table.origin s) (f.leave s))
  obtain ⟨z,j,u,q⟩ : ∃ z,a+(c-4)≤z ∧ z<a+(c-2) ∧ P z := by
    by_cases m : y=c-3
    · exact ⟨_,by omega,by omega,f.pre⟩
    exact ⟨_,by omega,by omega,f.endB (c-3) (by omega) (by omega)⟩
  have g := anchor s ll hl hh (f.toCore s (x:=r) (by omega) (by omega) q p
    (.inr ⟨j,by omega,by omega⟩) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (.inr f.first))
  rw [swapped] at g
  exact Hall.done (survives q (by omega) (by omega)) g

theorem Flat.answer (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ol : OriginLaw a c) (f : Flat a c y r P)
    (l : a≤z) (p : P z) : Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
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
  exact f.outer s (by omega) p

#print axioms Flat.answer
end
end NearPass.Switch.Rails
