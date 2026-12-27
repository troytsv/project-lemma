import NearLineMiddleFringeFinish
import NearLineMiddleFringeBrief
import NearLineMiddleAnchorPenRet
import NearLineMiddleProtectedHingePlain
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


def RimSplitLaw (a c : Nat) := ∀ {P l q}, Hinge.Split a c l P → 3≤l → l≤c-7 → 2≤q →
  q%2=0 → q<l-1 →
  (∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-4) ∧ z≠a+(c-3) ∧ z≠a+(c-1) ∧ z≠a+(c-1+q))) →
  (∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+(c-4) ∧ z≠2*a+l)) →
  (∀ z,3*a≤z → P z → 3*a+q≤z) → Loss a c off P

structure Nick (a c l : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤l
  odd : l%2=1
  hi : l≤c-7
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-3) ∧ z≠a+(c-1))
  left : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+(c-3) ∧ z≠2*a+l)
  bound : ∀ z,P z → z<3*a+(l-1)
  none : ¬P (3*a)
  gap : pairs P (3*a+2) (3*a+(l-1))
  tip : P (3*a+1)

structure Lip (a c h i q : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤h
  odd : h%2=1
  hi : h≤c-7
  iy : c-2≤i
  im : i≠c-1
  iq : q=max 1 (i-(c-1))
  oq : q%2=1
  qh : q≤h-2
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+h ∧ z≠a+(c-3) ∧ z≠a+(c-1) ∧ z≠a+i)
  left : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+h)
  high : ∀ z,3*a≤z → (P z ↔ 3*a+q≤z ∧ z<3*a+(h-1))

def LipLaw (a c : Nat) := ∀ {h i q P}, Lip a c h i q P → Loss a c off P

theorem Nick.free (s : Size a c) (u : Nick a c l P) : AFree a c P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  apply LowC.aQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    ((u.row _ (by omega) (by omega)).mpr (by omega))
  intro j g e v
  by_cases d:j=c-2
  · subst j
    right
    have : pop P (2*a) (2*a+(c-3))+1=2*a+(c-3)-2*a :=
      Spine.missingCount (i:=2*a+l) (by omega) (by omega)
        (by intro z b t;rw [u.left _ b (by omega)];omega)
    unfold T;rw [NearRim.popAdd _ (j:=2*a+(c-3)) (by omega) (by omega),
      pop0 (l:=2*a+(c-3)) (by intro z b t;rw [u.left _ (by omega) (by omega)];omega)]
    omega
  have :=LowC.oneAt ((u.row (2*a-2) (by omega) (by omega)).mpr (by omega)) (l:=a+k a c+j) (r:=2*a)
    (by omega) (by omega) (by omega) (by omega) e v
  omega

end
end NearPass.Index
