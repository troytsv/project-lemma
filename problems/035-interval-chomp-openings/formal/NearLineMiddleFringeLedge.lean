import NearLineMiddleFringeSlide
import NearLineMiddleFringeEvenFinish
import NearLineMiddleRidgeOneShort
import NearLineMiddleProtectedHingeLaw
import NearLineMiddlePassSkew
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


structure Ledge (a c l : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤l
  odd : l%2=1
  hi : l≤c-7
  row : ∀ z,a≤z → z<2*a → P z
  left : ∀ z,2*a≤z → z<2*a+k a c → (P z ↔ z≠2*a+l)
  zero : ¬P (2*a+k a c)
  gap : ∀ z,3*a-4≤z → z<3*a-1 → ¬P z
  tail : pop P (2*a+k a c) (3*a-1)%2=0
  empty : ¬P (3*a)
  strip : pairs P (3*a+2) (3*a+(l-1))
  limit : ∀ z,P z → z<3*a+(l-1)

structure Shelf (a c l : Nat) (P : Board) : Prop extends Ledge a c l P where
  no : ¬P (3*a-1)
  first : ¬P (3*a+1)

theorem Fringe.ledge (s : Size a c) (u : Fringe a c l P) : Ledge a c l P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  refine ⟨u.toFrame,u.lo,u.odd,u.hi,u.row,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z b d;rw [u.left _ b (by omega)];omega
  · rw [u.left _ (by omega) (by omega)];omega
  · intro z b d;rw [u.left _ (by omega) (by omega)];omega
  · rw [NearRim.popAdd _ (j:=2*a+k a c+1) (by omega) (by omega),
      pop0 (r:=2*a+k a c+1) (by intro z b d;rw [u.left _ (by omega) (by omega)];omega),
      NearRim.popAdd _ (j:=3*a-4) (by omega) (by omega),
      popfull (r:=3*a-4) (by intro z b d;rw [u.left _ (by omega) (by omega)];omega),
      pop0 (l:=3*a-4) (by intro z b d;rw [u.left _ (by omega) (by omega)];omega)]
    omega
  · rw [u.high _ (by omega)];omega
  · intro z b d e;rw [u.high _ (by omega),u.high _ (by omega)];omega
  intro z p;by_cases h:3*a≤z
  · have :=(u.high _ h).mp p;omega
  omega

theorem Ledge.free (s : Size a c) (u : Ledge a c l P) : AFree a c P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  apply LowC.lowQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    (u.row _ (by omega) (by omega)) (fun _=>u.row _ (by omega) (by omega))
  unfold U;rw [popfull (fun _ b d=>u.row _ b (by omega))];omega

end
end NearPass.Index
