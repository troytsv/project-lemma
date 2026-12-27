import NearLineMiddleLowCOddLast
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem OddPlate.prev (s : Size a c) (sh : ShortLaw a c)
    (u : OddPlate a c l t P) (p : P (a+(a-2))) :
    ¬Loss a c off (cut a c P (a+(a-2))) := by
  have := s.width;have := s.offset;have := s.even;have := u.rem;have := u.lt;have := u.lo
  have km : k a c=a+1-c := rfl
  obtain ⟨i,h⟩ : ∃ i, (l=1 ∧ i=3) ∨ (3≤l ∧ i=2) := by
    by_cases d : l=1
    · exact ⟨3,by omega⟩
    exact ⟨2,by omega⟩
  let Q := duo a c P (a+(a-2)) (a+i)
  have low (z : Nat) (b : a≤z) (r : z<a+(c-2)) : Q z ↔ z≠a+i := by
    unfold Q;rw [duoBefore (by omega) (by omega)]
    refine ⟨by omega,fun d => ⟨?_,by omega⟩⟩
    rw [←Nat.add_sub_of_le b];exact u.low _ (by omega)
  have last : Q (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.full _ (by omega) (by omega))
  have suffix (x : Nat) (r : x≤c-3) : H a c Q x+1=2*a-(a+k a c+x) := by
    apply cutCount (x:=a+(a-2)) (by omega) (by omega)
    intro z b r; unfold Q; rw [duoBefore (by omega) (by omega)]
    exact ⟨by omega,fun d => ⟨u.full _ (by omega) r,by omega⟩⟩
  have t0 := suffix (c-3) (by omega)
  have d : H a c Q (c-3)=1 := by omega
  have q := u.low i (by omega)
  refine done (survives q (by omega) (by omega)) ?_
  change Loss a c off Q
  rcases h with ⟨rfl,rfl⟩|⟨b,rfl⟩
  · have n : above a Q+2=above a P := duoCount p q (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) c
    have v : U a Q (c-3)+1=a+(c-3)-a :=
      cutCount (x:=a+3) (by omega) (by omega) (fun z b h => low z b (by omega))
    have := u.even; have := suffix 2 (by omega)
    refine sh.two (P:=Q) ⟨duoFrame u.toFrame (by omega) (by omega),
      (low _ (by omega) (by omega)).mpr (by omega),(low _ (by omega) (by omega)).mpr (by omega),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((u.right _ (by omega) (by omega)).mpr (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((u.right _ (by omega) (by omega)).mpr (by omega)),?_⟩
      (by omega) ((low _ (by omega) (by omega)).mpr (by omega)) last (by omega)
      (by omega) (by omega) d (by omega)
    intro z t j
    by_cases e : z<3*a
    · have := (u.right _ j e).mp t.1.1; have := u.hi;unfold Q duo cut D at t;omega
    have := u.fourth _ (by omega) t.1.1;unfold Q duo cut D at t;omega
  obtain ⟨tw,n⟩ := u.oneTwin s b (.inr rfl) p
  have := suffix 1 (by omega)
  refine sh.one (P:=Q) tw n (fun t => (low _ (by omega) (by omega)).mp t rfl)
    ((low _ (by omega) (by omega)).mpr (by omega)) last d (by omega) ?_
  intro z b r e;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega

#print axioms OddPlate.prev

end
end NearPass.LowC
