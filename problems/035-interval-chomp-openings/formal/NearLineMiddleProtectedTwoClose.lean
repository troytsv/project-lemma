import NearLineMiddleProtectedTwoOdd
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Two Hall

theorem twoRowsLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) : TwoRowsLaw a c := by
  apply viaReach s ll hl
  intro P f h bad
  apply Classical.byContradiction
  intro r
  by_cases e : above a P%2=0
  · exact bad (Two.even s f e r)
  by_cases n : F a c P=0
  · exact nearOdd s ll hl f.toFrame (by omega) f.gap (by
      intro z p;exact Nat.lt_of_not_ge (fun l=>popVoid n l (f.bound _ p) p)) h
  exact bad (Two.odd s f (by omega) n r)

theorem oddFirst (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (d : ∀ z, P z → z<3*a) (p : P a) (g : ¬P (2*a))
    (n : above a P%2=0) (e : T a P a%2=0) (l : b<k a c) (q : P (2*a+b))
    (m : ∀ z, z<b → ¬P (2*a+z)) (o : b%2=1) :
    Loss a c off P :=
  (twoRowsLaw s ll hl ⟨f,d,p,g⟩).mpr
    (oddMin n e ⟨⟨l,q⟩,fun _ w=>Nat.le_of_not_gt (fun h=>m _ h w.2)⟩ o)

#print axioms twoRowsLaw
#print axioms oddFirst
end
end NearPass
