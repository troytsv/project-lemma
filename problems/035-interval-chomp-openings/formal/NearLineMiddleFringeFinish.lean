import NearLineMiddleFringePoke
import NearLineMiddleFringeEarly
import NearLineMiddleFringeCenter
import NearLineMiddleFringeEnd
import NearLineMiddleFringePen
import NearLineMiddleFringeShort
import NearLineMiddleFringeNotch
import NearLineMiddleRidgeOneJoin
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Fringe.notch (s : Size a c) (u : Fringe a c l P) :
    Notch a c l (duo a c P (a+(c-1)) (a+(c-3))) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.lo,u.odd,u.hi,?_,?_,?_⟩
  · intro z v r;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ v r)];omega
  · intro z v r;rw [duoEq,u.left _ v r];unfold D;omega
  intro z v;rw [duoEq,u.high _ v];unfold D;omega

theorem Fringe.earlyB (s : Size a c) (u : Fringe a c l P) (b : i<c-2) :
    won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  by_cases t:i%2=0 ∧ 0<i ∧ i<l
  · exact u.early s (by omega) t.2.2 t.1
  by_cases y:l<i ∧ i%2=1
  · exact u.past s y.1 b y.2
  have f:=u.ledge s
  have n : U a P (c-2)%2=0 :=by unfold U;rw [popfull (by intro z h v;exact u.row _ h (by omega))];omega
  have last:=u.row (2*a-1) (by omega) (by omega)
  apply LowC.hitLow s (lowLaw s) u.toFrame n (by omega) (Guarded.lastH s last) last b
    (u.row _ (by omega) (by omega)) (u.row _ (by omega) (by omega))
    ((f.left _ (by omega) (by omega)).mpr (by omega))
  by_cases j:i≤l
  · unfold T;rw [popfull (by intro z h v;rw [f.left _ h (by omega)];omega)];omega
  have m:T a P i+1=2*a+i-2*a:=Spine.missingCount (i:=2*a+l) (by omega) (by omega)
    (fun _ h v=>f.left _ h (by omega))
  omega

theorem fringe (s : Size a c) (sw : Hinge.GuardedLaw a c) (nl : NotchLaw a c) : FringeLaw a c := by
  intro l P u
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have f:=u.ledge s
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨z,p,w⟩
  by_cases h:z<a
  · exact f.free s _ h ⟨p,w⟩
  by_cases e:z<2*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    by_cases m:i<c-2
    · exact u.earlyB s m w
    by_cases t:i=c-1
    · subst i
      exact done (survives (u.row (a+(c-3)) (by omega) (by omega)) (by omega) (by omega))
        (nl (u.notch s)) w
    by_cases d:i≤a-3
    · exact f.high s sw (by omega) d (by intros;omega) w
    exact f.last s (by omega) (by omega) w
  by_cases j:z<3*a
  · by_cases d:z=3*a-1
    · subst z;have y:=(u.link s sw).1;exact done y.1 y.2 w
    by_cases y:z<2*a+(c-3)
    · obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      exact f.short s (centerReady s) (handles s) p (by omega) w
    have :=(u.left _ (by omega) j).mp p
    have q:=(f.pen s p (by omega) (by omega)).1
    exact done q.1 q.2 w
  have :=(u.high _ (by omega)).mp p
  by_cases d:z=3*a+1
  · subst z;have y:=(u.link s sw).2;exact done y.1 y.2 w
  exact u.poke s sw (w:=2*((z-3*a)/2)) (by omega) (by omega) (by omega) (by omega) w

#print axioms fringe

end
end NearPass.Index
