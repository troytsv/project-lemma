import NearLineMiddleAnchorReserveOdd
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem cascade (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Family a c P) : Loss a c off P := by
  apply solve (Family a c) _ f
  rintro Q ⟨r,u,f⟩
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have cnt := f.toPanel.count s
  have ec := f.toPanel.cnt s
  have core := f.toPanel
  refine ⟨fun z p=>by have:= f.roof z p;omega,
    f.high.noAttack s ll hl f.toFrame (f.prefixB 0 (by omega)) (by omega),?_⟩
  intro z l p
  by_cases v : 3*a≤z
  · exact f.fourth s v p
  by_cases w : 2*a≤z
  · have u:=(f.row _ w (by omega)).mp p
    apply Or.inl
    by_cases e : r%2=0
    · by_cases b : z=2*a
      · subst z;exact core.even0 s tl e
      exact core.evenC s ll e (by omega) u p
    by_cases b : z=2*a
    · subst z
      have g:=(core.oddHigh s tl (by omega) (by omega) (by omega)
        (f.high.high (z:=a+2*(c-1)) s (by omega) (by omega))).2
      exact done g.1 g.2
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le w
    by_cases k : i%2=0
    · exact core.evenCMove s pl (by omega) (by omega) (by omega) k
    exact core.oddCMove s ll hl hh sl pl tl ol (by omega) (by omega) (by omega) (by omega)
  by_cases g : z=a
  · subst z;exact .inl (f.atZero s ll)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases t : i<r ∧ i%2≠r%2
  · by_cases g : i=1
    · subst i; exact f.one s ol (by omega)
    exact f.opposite s (by omega) t.1 t.2
  apply Or.inl
  by_cases o : r%2=0
  · exact core.evenB s ll hl hh o (by omega) (by omega) p (by omega)
  by_cases j : i<c-2
  · exact core.oddB s ll (by omega) (by omega) j p (by omega)
  have n := (core.oddHigh s tl (by omega) (by omega) (by omega) p).1
  exact done n.1 n.2

theorem fall (s : Size a c) (f : Stage a c r u P) : Loss a c off P :=
  cascade s (lowLaw s) (Table.highRule s) (common s).hall
    (Table.shortRule s) (Table.prot s) (Table.double s) (Table.origin s) ⟨_,_,f⟩

#print axioms cascade
#print axioms fall
end
end NearPass.Anchor.Reserve
