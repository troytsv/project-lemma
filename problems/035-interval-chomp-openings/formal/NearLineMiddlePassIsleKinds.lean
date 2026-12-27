import NearLineMiddlePassIsleSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def Island (a c : Nat) (P : Board) :=
    ¬P (3*a) ∨ ∃ u, u<c-2 ∧ P (3*a+u) ∧ Anchor.Reserve.Run P (3*a) (3*a+u) ∧ Anchor.Reserve.Tail a c P u

def IsleStepLaw (a c : Nat) := ∀ {P i x}, IsleSix a c i P → ¬Bad a c P → weight a c P%2=1 →
    Island a c P → (P (3*a) → P (3*a+1)) →
    (∀ t,2≤t → t<c-2 → t%2=0 → Quiet a c P (a+t)) →
    (x<3*a ∨ 3*a+(c-2)≤x) → Quiet a c P x

def Top3 (a c : Nat) (P : Board) :=
  Switch.Trace P (3*a) (3*a+(c-5)) 3 ∧
    ∀ z, 3*a+(c-5)≤z → z<3*a+(c-2) → P z

def Top2 (a c : Nat) (P : Board) :=
  Switch.Trace P (3*a) (3*a+(c-8)) 2 ∧
  ∃ u, c-5≤u ∧ u<c-2 ∧ ∃ h, (h=c-6 ∨ h=c-4 ∧ c-4≤u) ∧
    ∀ z, 3*a+(c-8)≤z → z<3*a+(c-2) → (P z ↔ z<3*a+h ∨ z=3*a+u)

def Top1 (a c : Nat) (P : Board) := ∃ w u, (w=c-7 ∨ w=c-9) ∧ c-4≤u ∧ u<c-2 ∧
    Switch.Trace P (3*a) (3*a+w) 1 ∧ ∃ h, (h=w+2 ∨ w=c-9 ∧ h=c-4) ∧
    ∀ z, 3*a+w≤z → z<3*a+(c-2) → (P z ↔ z<3*a+w+2 ∨ 3*a+(c-6)≤z ∧ z<3*a+h ∨ z=3*a+u)

def OpenSix (a c : Nat) := ∀ {P i}, IsleSix a c i P →
    (Top3 a c P ∨ Top2 a c P ∨ Top1 a c P) → Loss a c off P


end
end NearPass.Index
