import NearLineMiddlePassStripBridge
import NearLineMiddlePassStripEnd
import NearLineMiddleFringeBrief
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

variable {w : Nat}

theorem Double.inner (s : Size a c) (sw : Hinge.GuardedLaw a c) (f : Double a c i l r P)
    (j : 2≤l) (o : r%2=0) : Quiet a c P (2*a+(r+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := f.sep;have := f.high
  let w := 2*(l/2)
  have we : w%2=0 ∧ 2≤w ∧ w<r ∧ (l=w ∨ l=w+1) := by unfold w;omega
  let A := filled a c P
  have g : Scar a c i A := fill s f.toCore f.roof
  let b := a+(c-1+w)
  have be : b=a+(c-1+w) := rfl
  let Q := duo a c P (2*a+(r+1)) b
  let R := duo a c (duo a c A (2*a+(r+1)) b) (3*a+w+1) (3*a+r)
  have shape : ∀ z, 3*a≤z → (R z ↔ 3*a+w≤z ∧ z<3*a+r ∧ z≠3*a+w+1) := by
    intro z j;unfold R;rw [duoEq,duoEq];unfold D
    constructor
    · rintro ⟨⟨_,_⟩,_⟩;omega
    intro y;exact ⟨⟨g.lowD _ (by omega) (by omega),by omega⟩,by omega⟩
  have real : ∀ z, 3*a≤z → (Q z ↔ 3*a+w≤z ∧ z<3*a+r ∧ z≠3*a+l) := by
    intro z j;unfold Q;rw [duoEq];unfold D
    constructor
    · rintro ⟨p,h⟩;have := (f.mask _ j (by omega)).mp p;omega
    intro y;exact ⟨(f.mask _ j (by omega)).mpr (by omega),by omega⟩
  have lower : ∀ z, z<3*a → (Q z ↔ R z) := by
    intro z h;unfold Q R;symm;rw [duoSame (by omega) (by omega) (by omega) (by omega),duoEq,duoEq]
    have : A z ↔ P z := or_iff_left (by omega)
    rw [this]
  have m : Hinge.Shift a c (r+1) w R := by
    refine ⟨duoFrame (duoFrame g.toFrame (by omega) (by omega)) (by omega) (by omega),
      we.2.1,we.1,by omega,by omega,by omega,?_,?_,(shape _ (by omega)).mpr (by omega),?_,?_⟩
    · intro z h;rw [←lower _ (by omega)];unfold Q
      rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
    · intro z h;rw [←lower _ (by omega)];unfold Q;rw [duoEq];unfold D
      exact ⟨by rintro ⟨_,_⟩;omega,fun p=>⟨f.before s (by omega) (by omega),by omega⟩⟩
    · intro z h v d;rw [shape _ (by omega),shape _ (by omega)];omega
    intro z p;by_cases k : z<3*a
    · exact .inl k
    have := (shape _ (by omega)).mp p;omega
  apply refute (y:=b)
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  change Loss a c off Q
  rcases we.2.2.2 with h|h
  · refine Bridge.BridgePair.complete s sw (P:=R) (t:=c-1+w) (l:=r+1) (w:=w)
      ⟨m.panel s,duoFrame f.toFrame (by omega) (by omega),?_,?_,?_⟩
    · rw [real _ (by omega)];omega
    · rw [real _ (by omega)];omega
    intro z j v;by_cases g : z<3*a
    · exact lower _ g
    rw [real _ (by omega),shape _ (by omega)];omega
  have eq : Q=R := by
    funext z;apply propext
    by_cases g : z<3*a
    · exact lower _ g
    rw [real _ (by omega),shape _ (by omega)];omega
  rw [eq];exact Hinge.shiftLaw s (lowLaw s) (Table.highRule s) sw m

#print axioms Double.inner

end
end NearPass.Index
