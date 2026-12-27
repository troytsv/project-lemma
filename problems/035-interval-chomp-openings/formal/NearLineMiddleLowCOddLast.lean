import NearLineMiddleLowCOdd
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem OddPlate.last (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : OddPlate a c l t P) :
    ¬Loss a c off (cut a c P (2*a-1)) := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.rem;have := u.lt
  have km : k a c=a+1-c := rfl
  have b : P a := u.start 0 (by omega)
  have q : P (2*a-1) := u.full _ (by omega) (by omega)
  let Q := duo a c P (2*a-1) a
  have d : above a Q+2=above a P := duoCount q b (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have f : Frame a c Q := duoFrame u.toFrame (by omega) (by omega)
  have bound : ∀ z, Q z → z<2*a := by
    intro z p;have := u.zone s z p.1.1;unfold Q duo cut D at p;omega
  have lo (x : Nat) (r : x≤c-1) : U a Q x=x-1 := by
    by_cases j : x=0
    · subst x;unfold U;rw [pop0 (by intro z l r; omega)]
    have t : pop Q a (a+x)+1=a+x-a := by
      apply cutCount (x:=a) (by omega) (by omega)
      intro z b h;unfold Q;rw [duoBefore (by omega) (by omega)]
      refine ⟨by omega,fun k => ⟨?_,by omega⟩⟩
      rw [←Nat.add_sub_of_le b];exact u.start _ (by omega)
    unfold U;omega
  refine done (survives b (by omega) (by omega)) ((hh.pure f bound).mpr
    ⟨by omega,classify s ll hl f ?_ ?_⟩)
  · intro x r z
    have n := lo x (by omega)
    have t : H a c Q x+1=2*a-(a+k a c+x) := by
      apply cutCount (x:=2*a-1) (by omega) (by omega)
      intro z b h;unfold Q;rw [duoBefore (by omega) (by omega)]
      exact ⟨by omega,fun k => ⟨u.full _ (by omega) h,by omega⟩⟩
    have := z.1;have := z.2.1;omega
  intro _ _ t;have := t.lowOdd;have := lo (c-1) (by omega);omega

theorem OddPlate.oneTwin (s : Size a c) (u : OddPlate a c l t P)
    (l' : 3≤l) (e : (l<i ∧ i<c-2) ∨ i=a-2) (p : P (a+i)) :
    Twin a c 1 (duo a c P (a+i) (a+2)) ∧ above a (duo a c P (a+i) (a+2))%2=0 := by
  have := s.width;have := s.offset;have := u.lt;have := u.lo;have := u.hi
  have n : above a (duo a c P (a+i) (a+2))+2=above a P := duoCount p (u.low 2 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low 0 (by omega)),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low 1 (by omega)),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((u.right _ (by omega) (by omega)).mpr (by omega)),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((u.right _ (by omega) (by omega)).mpr (by omega)),?_⟩,by omega⟩
  intro z q b
  by_cases v : z<3*a
  · have := (u.right _ b v).mp q.1.1;unfold duo cut D at q;omega
  have := u.fourth _ (by omega) q.1.1;unfold duo cut D at q;omega

theorem OddPlate.oneLow (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) (u : OddPlate a c l t P)
    (l' : 3≤l) (b : l<i) (r : i<c-2) (o : i%2=1) (p : P (a+i)) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := u.rem
  obtain ⟨q,n⟩ := u.oneTwin s l' (.inl ⟨b,r⟩) p
  refine done (survives (u.low 2 (by omega)) (by omega) (by omega))
    (oneY (P:=duo a c P (a+i) (a+2)) s ll hl hh ext q n (by omega) r o ?_ ?_)
  · intro z w;rw [duoBefore (by omega) (by omega)]
    exact ⟨by omega,fun h => ⟨u.low z w,by omega⟩⟩
  intro z b r;have km : k a c=a+1-c := rfl;exact (duoSame (by unfold k at b;omega) (by unfold k at b;omega)
    (by omega) (by omega)).mpr (u.full z b r)

#print axioms OddPlate.last

end
end NearPass.LowC
