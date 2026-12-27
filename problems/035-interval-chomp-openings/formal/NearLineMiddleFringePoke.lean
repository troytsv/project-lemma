import NearLineMiddleFringeBridgeClose
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Hinge Bridge

theorem Fringe.model (s : Size a c) (u : Fringe a c l P)
    (b : 2≤w) (e : w%2=0) (v : w<l-1) :
    Shift a c l w (duo a c P (3*a+w+1) (a+(c-1+w))) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (3*a+w+1) (a+(c-1+w))
  have h (z) (t : 3*a≤z) : Q z ↔ z=3*a+w ∨ 3*a+(w+2)≤z ∧ z<3*a+(l-1) :=by
    unfold Q;rw [duoEq,u.high _ t];unfold D;omega
  refine ⟨duoFrame u.toFrame (by omega) (by omega),b,e,v,by omega,u.odd,?_,?_,
    (h _ (by omega)).mpr (by omega),?_,?_⟩
  · intro i d;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ (by omega) (by omega))];omega
  · intro i d;rw [duoEq,u.left _ (by omega) (by omega)];unfold D;omega
  · intro z d r t
    change Q z ↔ Q (z+1)
    rw [h _ (by omega),h _ (by omega)];omega
  intro z p;by_cases d:z<3*a
  · exact .inl d
  exact .inr ((h _ (by omega)).mp p)

theorem Fringe.poke (s : Size a c) (sw : GuardedLaw a c) (u : Fringe a c l P)
    (b : 2≤w) (e : w%2=0) (v : w<l-1) (d : z=3*a+w ∨ z=3*a+w+1) :
    won a c (cut a c P z) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have m:=u.model s b e v
  have q:=u.row (a+(c-1+w)) (by omega) (by omega)
  apply done (survives q (by omega) (by omega))
  rcases d with rfl|rfl
  · apply BridgePair.loss s sw (P:=duo a c P (3*a+w+1) (a+(c-1+w))) (l:=l) (w:=w)
      (t:=c-1+w) (Q:=duo a c P (3*a+w) (a+(c-1+w))) _ (by omega)
    refine ⟨m.panel s,duoFrame u.toFrame (by omega) (by omega),fun p=>p.1.2 (.inl rfl),?_,?_⟩
    · rw [duoEq,u.high _ (by omega)];unfold D;omega
    intro i j h;rw [duoEq,duoEq]
    apply and_congr_right;intro p
    have :=(u.ledge s).limit _ p;unfold D;omega
  exact Hinge.shiftLaw s (lowLaw s) (Table.highRule s) sw m

#print axioms Fringe.poke

end
end NearPass.Index
