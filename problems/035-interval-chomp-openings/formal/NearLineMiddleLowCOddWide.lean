import NearLineMiddleLowCOdd
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem OddPlate.wide (s : Size a c) (u : OddPlate a c l t P)
    (p : P (a+i))
    (either : (c-2≤i ∧ i<t ∧ i%2=0 ∧ x=3*a+(l-1) ∧ v=i) ∨
      (c-2+l<i ∧ i≤a-3 ∧ x=2*a+(t-1) ∧ v=t-1)) :
    P x ∧ cut a c P (a+i) x ∧ Wide a c l (duo a c P (a+i) x) := by
  have := s.width;have := s.offset;have := s.even
  have := u.lt;have := u.odd;have := u.span;have := u.lo;have := u.rem
  have km : k a c=a+1-c := rfl
  have p' : P x := by
    rcases either with ⟨_,_,_,rfl,_⟩|⟨_,_,rfl,_⟩
    · exact u.top
    exact (u.right _ (by omega) (by omega)).mpr (by omega)
  refine ⟨p',⟨p',by unfold D;omega⟩,?_⟩
  let Q := duo a c P (a+i) x
  change Wide a c l Q
  have cq (z : Nat) (h : 2*a≤z) : Q z ↔ z<2*a+v ∧ z≠2*a+l := by
    unfold Q;rw [duoEq]
    by_cases b : z<3*a
    · rw [u.right _ h b];unfold D;omega
    refine iff_of_false (fun j => ?_) (by omega)
    have := u.fourth _ (by omega) j.1;unfold D at j;omega
  have low (z : Nat) (b : z<a+(c-2) ∨ 2*a-2≤z) (d : z<2*a) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have n : above a Q=above a (cut a c P (a+i)) := cPop (by omega) (by omega)
  have n' : above a (cut a c P (a+i))+1=above a P := dPop (by omega) (by omega) (by omega) p
  have := u.even
  refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,by omega,u.lt,u.rem,
    fun i r => (cq _ (by omega)).mpr (by omega),fun t => by have := (cq _ (by omega)).mp t;omega,
    fun i b => (low _ (by omega) (by omega)).mpr (u.low _ b),
    (low _ (by omega) (by omega)).mpr (u.full _ (by omega) (by omega)),
    (low _ (by omega) (by omega)).mpr (u.full _ (by omega) (by omega)),
    by omega,?_,?_⟩
  · intro z t
    by_cases h : z<2*a
    · omega
    have := (cq _ (by omega)).mp t;omega
  · have ct : T a Q (c-2)+1=2*a+(c-2)-2*a := by
      apply cutCount (x:=2*a+l) (by omega) (by omega)
      intro z b r;rw [cq _ b];omega
    omega
  intro z b r h; rw [cq _ (by omega),cq _ (by omega)];omega

theorem OddPlate.takeD (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (pr : ProtectedLaw a c) (u : OddPlate a c l t P) :
    ¬Loss a c off (cut a c P (3*a+(l-1))) := by
  have := s.offset;have := s.width;have := u.lo;have := s.even
  have p := u.start (c-2) (by omega)
  refine done (survives p (by omega) (by omega)) ?_
  change Loss a c off (duo a c P (3*a+(l-1)) (a+(c-2)))
  rw [swapped]
  exact wideGood s ll hl hh pr (u.wide (v:=c-2) s p (.inl (by omega))).2.2

#print axioms OddPlate.wide

end
end NearPass.LowC
