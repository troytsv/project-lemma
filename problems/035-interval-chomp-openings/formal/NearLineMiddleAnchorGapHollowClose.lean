import NearLineMiddleAnchorGapPostHit
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Hollow.boundary (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Hollow a c r P) :
    won a c (cut a c P (a+(c-3))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have p := f.get (z:=a) (by omega) (by omega) (by omega)
  have q := f.get (z:=a+(c-3)) (by omega) (by omega) (by omega)
  have g : above a (duo a c P (a+(c-3)) a)+2=above a P :=
    duoCount q p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  apply done (survives p (by omega) (by omega))
  change Loss a c off (duo a c P (a+(c-3)) a)
  refine pureLeft s ll hl hh (duoFrame f.toFrame (by omega) (by omega)) ?_ (by omega) ?_ ?_
  · intro z p;have := f.roof _ p.1.1;have := p.2;have := p.1.2; unfold D at *;omega
  · intro z b v;rw [duoBefore (by omega) (by omega),f.row _ b (by omega)];omega
  intro z b v;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact f.row _ (by omega) v


theorem hollow (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (g : Hollow a c r P) : Loss a c off P := by
  apply solve (Hollow a c r) _ g
  intro Q f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.wave.low;have := f.wave.high;have := f.wave.odd
  have z : Q a := f.get (by omega) (by omega) (by omega)
  have h : Q (2*a-1) := f.get (by omega) (by omega) (by omega)
  refine ⟨fun z p=>by have := f.roof _ p;omega,?_,?_⟩
  · apply LowC.aQuiet s ll hl f.toFrame z
    intro x u n b
    by_cases j : x<c-3
    · have := LowC.oneAt h (l:=a+k a c+x) (r:=2*a) (by omega) (by omega)
        (by omega) (by omega) n (f.get (z:=2*a-3) (by omega) (by omega) (by omega))
      omega
    by_cases e : x=c-3
    · subst x;exact .inr (f.front s)
    left;unfold U;rw [popfull (fun z l r => f.get l (by omega) (by omega))];omega
  intro i b p
  by_cases l : 2*a+3≤i
  · exact f.pair s p l
  left
  by_cases t : 2*a≤i
  · rcases (show i=2*a ∨ i=2*a+1 ∨ i=2*a+2 by omega) with rfl|rfl|rfl
    · exact done (survives f.two (by omega) (by omega)) (f.clear s tl)
    · exact False.elim (f.one p)
    apply done (survives f.origin (by omega) (by omega))
    change Loss a c off (duo a c Q (2*a+2) (2*a))
    rw [swapped];exact f.clear s tl
  by_cases last : i=2*a-1
  · subst i;exact done (survives f.two (by omega) (by omega)) (Gap.rest s ll hl tl ol (f.rest s))
  by_cases x : i=a
  · subst i
    have n : above a (cut a c Q a)+1=above a Q := dPop (by omega) (by omega) (by omega) p
    have := f.eb s
    exact farOdd s ll hl (f.toFrame.keep (by omega)) (by omega)
      (fun z q => by have := q.2;unfold D at this;omega)
      (fun z q g => by have := q.2;unfold D at this;omega)
  have := (f.row _ b (by omega)).mp p
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le b
  by_cases v : y<c-3
  · exact f.lowB s ll hl hh sl tl ol (by omega) v p
  by_cases e : y=c-3
  · subst y;exact f.boundary s ll hl hh
  by_cases d : y≤a-5
  · exact f.midB s ll hl hh sl tl ol (by omega) d
  exact done (survives (f.get (z:=a+(c-2)) (by omega) (by omega) (by omega)) (by omega) (by omega))
    (post s ll hl hh sl tl ol (f.endB s (y:=y) (by omega)))

#print axioms hollow
end
end NearPass.Anchor.Gap
