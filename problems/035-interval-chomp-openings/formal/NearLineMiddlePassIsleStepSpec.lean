import NearLineMiddlePassIsleKinds
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def IsleDryLaw (a c : Nat) := ∀ {P i}, Flex a c i P → i<a-4 →
    ¬P (3*a-3) → ¬P (3*a-2) → ¬P (3*a-1) → ¬Bad a c P → weight a c P%2=1 →
    Island a c P → (P (3*a) → P (3*a+1)) → Loss a c off P

def BriefPoint (a c : Nat) (P : Board) := ∃ u, u≤c-5 ∧ P (3*a+u) ∧
    Anchor.Reserve.Run P (3*a) (3*a+u) ∧ ∀ z,3*a+u<z → z<3*a+(c-4) → ¬P z

def IsleFull (a c : Nat) := ∀ {i P}, Four a c i P → i<a-4 → Dawn a c P →
    weight a c P%2=0 → (Ready a c P ∨ BriefPoint a c P) → ¬Bad a c P → Loss a c off P

def DawnLaw (a c : Nat) := ∀ {i P t}, Four a c i P → i<a-4 → Dawn a c P →
    2≤t → t<c-2 → t%2=0 → Quiet a c P (a+t)


end
end NearPass.Index
