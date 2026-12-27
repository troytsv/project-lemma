import NearLineMiddleProtectedSpineExtend
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem extraPair (s : Size a c) (ext : ExtendedELaw a c) (u : Extra a c r P)
    (l : a+(c-2)<x) (h : x<2*a) (p : P x) :
    pair a c P (a+(c-2)) x := by
  have := s.width;have := s.offset
  have q := u.low (c-2) (by omega)
  refine both q p (by omega) (by omega) (by omega)
    (extraBase s ext u (duoFrame u.toFrame (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_)
  · intro z p;have := u.bound _ p.1.1;have := p.1.2;unfold k at *;unfold D at this;omega
  · intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro i v;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low i (by omega))
  · have := duoCount (a:=a) (l:=a) (r:=2*a) q p
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    have := u.total;unfold above at *;omega
  by_cases e : x=2*a-2
  · exact .inl ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega)))
  exact .inr ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega)))

theorem extra (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Extra a c r P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even
  have hh := hallLaw s ll hl
  have ext : ExtendedELaw a c := extendedE s ll hl hh
  have n : U a P (c-2)%2=0 := by
    unfold U;rw [popfull (by intro z l h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact u.low _ (by omega))]
    omega
  have f := LowC.lowQuiet s ll hl u.toFrame (u.low 0 (by omega))
    (fun _=>u.high _ (by omega) (by omega)) n
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,q⟩
  by_cases l : x<a
  · exact f _ l ⟨p,q⟩
  by_cases z : x<a+(c-2)
  · exact extraCut s ext u (by omega) p z q
  by_cases e : x=a+(c-2)
  · subst x;exact (recursion.mp q).2 ⟨_,(extraPair s ext u (x:=2*a-1)
      (by omega) (by omega) (u.high _ (by omega) (by omega))).1⟩
  by_cases t : x<2*a
  · exact (recursion.mp q).2 ⟨_,(extraPair s ext u (by omega) t p).2⟩
  have := u.bound _ p
  exact LowC.nearPair s hh u.toFrame (fun _ p=>.inl (u.bound _ p)) u.total u.upper
    (by omega) (by unfold k at *;omega) p (u.filled _ u.pos) q

#print axioms extra
end
end NearPass.SpineBand
