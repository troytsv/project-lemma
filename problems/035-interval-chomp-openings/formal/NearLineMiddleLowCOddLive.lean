import NearLineMiddleLowCOddPrev
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem OddPlate.liveOne (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sh : ShortLaw a c)
    (u : OddPlate a c 1 t P) (b : 3≤i) (r : i<c-2) (p : P (a+i)) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.span
  obtain ⟨j,h⟩ : ∃ j, (i=3 ∧ j=5) ∨ (3<i ∧ j=3) := by
    by_cases v : i=3
    · exact ⟨5,by omega⟩
    exact ⟨3,by omega⟩
  have q := u.low j (by omega)
  let Q := duo a c P (a+i) (a+j)
  have n : above a Q+2=above a P := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have d : U a Q (c-2)+2=U a P (c-2) := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := (u.ready s (by omega)).2.2.2
  have := u.even
  have lo (z : Nat) (k : z<3) : Q (a+z) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low _ (by omega))
  refine done (survives q (by omega) (by omega)) (liveGood (P:=Q) s ll hl hh sh
    ⟨duoFrame u.toFrame (by omega) (by omega),lo 0 (by omega),lo 1 (by omega),lo 2 (by omega),
      by intro t;unfold Q duo cut D at t;omega,?_,by omega,by omega,?_⟩)
  · intro z l r
    unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega)]
    refine ⟨fun p k => u.hole ((show z=a+(c-2+1) by omega) ▸ p),fun k => ?_⟩
    rw [←Nat.add_sub_of_le (by omega : a≤z)]
    by_cases v : z-a<t
    · exact u.start _ v
    exact u.post _ (by omega) (by omega)
  intro z b'
  unfold Q;rw [duoEq]
  by_cases v : z<3*a
  · rw [u.right _ b' v];unfold D;omega
  have d : P z ↔ z=3*a := by
    refine ⟨fun t => by have := u.fourth _ (by omega) t;omega,?_⟩
    rintro rfl;exact u.top
  rw [d];unfold D;omega

theorem OddPlate.lowB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sh : ShortLaw a c) (ext : ExtendedELaw a c)
    (u : OddPlate a c l t P) (r : i<c-2) (p : P (a+i)) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := u.rem;have := u.lt
  by_cases g : i=0 ∨ (i≤l ∧ i%2=1) ∨ (l<i ∧ i%2=0)
  · exact u.hit s ll (by omega) r p g
  by_cases e : i≤l
  · exact u.toE (b:=i) s ext p (u.low (i+1) (by omega)) (by omega) (by omega)
      (by omega) (by omega) (by omega) e (by omega) (by omega) (by intros;omega) (by omega)
  by_cases v : l=1
  · subst l;exact u.liveOne s ll hl hh sh (by omega) r p
  exact u.oneLow s ll hl hh ext (by omega) (by omega) r (by omega) p

#print axioms OddPlate.lowB

end
end NearPass.LowC
