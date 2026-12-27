import NearLineMiddleRidgeOneCanopy
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Ridge.trim (s : Size a c) (u : Ridge a c h P)
    (lo : 2*a+k a c+2≤x) (o : x%2=0)
    (v : x+1<3*a-5 ∧ y=x+1 ∨ x=3*a-5 ∧ (y=3*a-4 ∨ y=3*a-3))
    (q : P y) : Ridge a c (min h (x-(2*a+k a c))) (duo a c P x y) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even;have ke : k a c=a+1-c := rfl
  have := u.lo;have := u.hi;have := u.even
  let n:= min h (x-(2*a+k a c))
  let Q:=duo a c P x y
  have e : n≤h ∧ 2≤n ∧ n%2=0 ∧ 2*a+k a c+n≤x ∧ (n=h ∨ 2*a+k a c+n=x) := by unfold n;omega
  change Ridge a c n Q
  refine ⟨u.transition s lo (by omega),by omega,by omega,by omega,?_,?_,?_,?_,?_,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.yes,fun t=>u.no t.1.1⟩
  · intro w d r
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.init _ d (by omega))
  · intro w d;unfold Q;rw [duoEq,u.rest w d];unfold D;omega
  · have j := (u.line s).sub (i:=2*a+k a c+n) (j:=3*a-5) (by omega) (by omega) (by omega)
    rcases v with ⟨r,rfl⟩|⟨r,_⟩
    · exact j.drop (i:=x) (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega)
    exact j.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  · intro d;rcases v with ⟨r,_⟩|⟨r,b⟩
    · unfold Q
      rw [duoSame (z:=3*a-5) (by omega) (by omega) (by omega) (by omega),
        duoSame (z:=3*a-4) (by omega) (by omega) (by omega) (by omega),
        duoSame (z:=3*a-3) (by omega) (by omega) (by omega) (by omega)]
      exact u.ends s
    have gone (z : Nat) (d : 3*a-5≤z) (r : z≤3*a-3) : ¬Q z := by
      unfold Q;rw [duoBefore (by omega) (by omega)]
      rintro ⟨p,f,g⟩
      rcases u.ends s with ⟨_,j⟩|⟨_,j⟩
      · have : y≠3*a-3:=fun h=>j (h ▸ q)
        exact j ((show z=3*a-3 by omega) ▸ p)
      have : y≠3*a-4:=fun h=>j (h ▸ q)
      exact j ((show z=3*a-4 by omega) ▸ p)
    exact .inl ⟨iff_of_false (gone _ (by omega) (by omega)) (gone _ (by omega) (by omega)),
      gone _ (by omega) (by omega)⟩
  intro d t;exact u.endpt (by omega) t.1.1

#print axioms Ridge.trim
end
end NearPass.Index
