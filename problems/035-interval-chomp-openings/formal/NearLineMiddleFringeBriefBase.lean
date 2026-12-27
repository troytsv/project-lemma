import NearLineMiddlePassChipShort
import NearLineMiddleAnchorExtTwo
import NearLineMiddlePassShellWin
import NearLineMiddleProtectedHingeLastClose
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


structure BriefBoard (a c : Nat) (P : Board) : Prop extends Frame a c P where
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-1))
  left : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+(c-1) ∧ z≠2*a+(c-3))
  bound : ∀ z,P z → z<3*a+(c-4)
  none : ¬P (3*a)
  gap : pairs P (3*a+1) (3*a+(c-5))
  tip : P (3*a+(c-5))

theorem BriefBoard.eb (s : Size a c) (u : BriefBoard a c P) : above a P%2=0 :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have h : above a P+1=2*a-a:=Spine.missingCount (i:=a+(c-1)) (by omega) (by omega) u.row
  omega

theorem BriefBoard.ec (s : Size a c) (u : BriefBoard a c P) : T a P a%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have t : pop P (2*a) (2*a+(c-1))+1=2*a+(c-1)-2*a :=
    Spine.missingCount (i:=2*a+(c-3)) (by omega) (by omega)
      (by intro z h v;rw [u.left _ h (by omega)];omega)
  unfold T;rw [NearRim.popAdd _ (j:=2*a+(c-1)) (by omega) (by omega),
    pop0 (l:=2*a+(c-1)) (by intro z b d;rw [u.left _ (by omega) (by omega)];omega)]
  omega

theorem BriefBoard.pairC (s : Size a c) (u : BriefBoard a c P)
    (b:2*a≤x) (d:x<3*a) (p:P x) : won a c (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine LowC.nearPair s (common s).hall u.toFrame ?_ (u.eb s) (u.ec s) b d p
    ((u.left _ (by omega) (by omega)).mpr (by omega))
  intro z h;by_cases v:2*a≤z ∧ z<3*a
  · have :=(u.left _ v.1 v.2).mp h;omega
  have :=u.bound _ h;omega

theorem BriefBoard.free (s : Size a c) (u : BriefBoard a c P) : AFree a c P :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply LowC.lowQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    ((u.row _ (by omega) (by omega)).mpr (by omega))
    (fun _=>(u.row _ (by omega) (by omega)).mpr (by omega))
  unfold U;rw [popfull (by intro z b d;rw [u.row _ b (by omega)];omega)];omega

end
end NearPass.Index
