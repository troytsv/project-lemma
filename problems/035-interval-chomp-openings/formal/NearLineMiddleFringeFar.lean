import NearLineMiddleFringeZero
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Fringe.far (s : Size a c) (u : Fringe a c l P) (d : 0<i) (v : i<c-2) :
    F a c (cut a c P (a+i))=(3*a-4-(2*a+k a c+i))+1 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=cut a c P (a+i)
  have col (z) (b:2*a+k a c≤z) (r:z<3*a) :
      Q z ↔ 2*a+k a c+i≤z ∧ z<3*a-4 ∨ z=3*a-1 :=by
    unfold Q cut;rw [u.left _ (by omega) r];unfold D;omega
  have last : Q (3*a-1):=(col _ (by omega) (by omega)).mpr (by omega)
  unfold F
  by_cases j:3*a-4≤2*a+k a c+i
  · have m : pop Q (2*a+k a c) (3*a)=1:=popSingle (by omega) (by omega) last
      (by intro z b r p;have :=(col _ b r).mp p;omega)
    rw [m];omega
  change pop Q _ _=_
  rw [NearRim.popAdd _ (j:=2*a+k a c+i) (by omega) (by omega),
    pop0 (r:=2*a+k a c+i) (by intro z b d;rw [col _ b (by omega)];omega),
    NearRim.popAdd _ (j:=3*a-4) (by omega) (by omega),
    popfull (r:=3*a-4) (by intro z b d;rw [col _ (by omega) (by omega)];omega),
    popSingle (l:=3*a-4) (by omega) (by omega) last
      (by intro z b d p;have :=(col _ (by omega) d).mp p;omega)]
  omega

theorem Fringe.past (s : Size a c) (u : Fringe a c l P)
    (d : l<i) (v : i<c-2) (o : i%2=1) : won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have f:=u.ledge s
  have m : T a P i+1=2*a+i-2*a := Spine.missingCount (i:=2*a+l) (by omega) (by omega)
    (fun _ b r=>f.left _ b (by omega))
  apply f.afterOdd s (by omega) v (by omega)
  rw [u.far s (by omega) v];omega

#print axioms Fringe.past

end
end NearPass.Index
