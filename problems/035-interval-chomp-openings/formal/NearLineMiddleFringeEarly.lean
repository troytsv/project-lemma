import NearLineMiddleFringeFar
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Fringe.early (s : Size a c) (u : Fringe a c l P) (d : 2≤i) (v : i<l) (o : i%2=0) :
    won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+(i-1))
  have b (z) (j:a≤z) (r:z<2*a) : Q z ↔ z≠a+i ∧ z≠a+(i-1):=by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ j r)]
  have g (z) (j:2*a≤z) (r:z<2*a+k a c) : Q z ↔ z<2*a+(i-1):=by
    unfold Q;rw [duoEq,u.left _ j (by omega)];unfold D;omega
  have m (z) (j:3*a≤z) : Q z ↔ 3*a+1≤z ∧ z<3*a+(i-1):=by
    unfold Q;rw [duoEq,u.high _ j];unfold D;omega
  have ei : F a c Q=F a c (cut a c P (a+i)):=by
    apply popEq
    intro z j r;unfold Q;rw [duoEq];unfold cut D
    exact and_congr_right (fun _=>by omega)
  have e:=u.far s (i:=i) (by omega) (by omega)
  apply done (survives (u.row (a+(i-1)) (by omega) (by omega)) (by omega) (by omega))
  refine Table.shifted s (P:=Q) (duoFrame u.toFrame (by omega) (by omega))
    ((b _ (by omega) (by omega)).mpr (by omega)) ?_
    (fun _ _ _=>(b _ (by omega) (by omega)).mpr (by omega))
    ((g _ (by omega) (by omega)).mpr (by omega)) ?_
    (fun _ _ _=>by rw [g _ (by omega) (by omega)];omega) (by omega) ?_
    (fun p=>(u.ledge s).empty p.1.1) ?_ (fun _ q=>by have :=(u.ledge s).limit _ q.1.1;omega)
  · intro z j r h;rw [b _ (by omega) (by omega),b _ (by omega) (by omega)];omega
  · intro z j r h;rw [g _ (by omega) (by omega),g _ (by omega) (by omega)];omega
  · intro z y l p r q;have :=(g _ (by omega) (by omega)).mp p
    have :=q.1.2;unfold D at this;omega
  intro z j r h;rw [m _ (by omega),m _ (by omega)];omega

end
end NearPass.Index
