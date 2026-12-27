import NearLineMiddlePassInnerClose
import NearLineMiddleFringeReserveSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def weight (a c : Nat) (P : Board) := pop P (3*a) (3*a+(c-2))

structure Flex (a c i : Nat) (P : Board) : Prop extends Core a c i P where
  wide : k a c+3≤i
  pin : ¬P (3*a+(c-2))
  roof : ∀ z, P z → z<4*a

def Four (a c i : Nat) (P : Board) := Flex a c i P ∧
    ¬P (3*a-3) ∧ ¬P (3*a-2) ∧ P (3*a-1) ∧ (i=a-4 → ¬P (4*a-5))

def Run3 (a c : Nat) (P : Board) := Switch.Trace P (3*a) (3*a+(c-2)) 3

def End3 (a c : Nat) (P : Board) := ∃ u,c-4≤u ∧ u<c-2 ∧ P (3*a+u) ∧
    Switch.Trace P (3*a) (3*a+u) 3 ∧ (∀ z,3*a+u<z → z<3*a+(c-2) → ¬P z)

structure Tall (a c : Nat) : Prop where
  four : ∀ {P}, Four a c (a-4) P → Run3 a c P → ¬Bad a c P → Loss a c off P
  six : ∀ {P}, Flex a c (a-4) P → ¬P (3*a-3) → P (3*a-2) → P (3*a-1) →
    ¬P (4*a-5) → End3 a c P → Loss a c off P
  twelve : ∀ {P}, Flex a c (a-4) P → ¬P (3*a-3) → ¬P (3*a-2) → P (3*a-1) →
    P (4*a-5) → End3 a c P → Loss a c off P

def FlankLaw (a c : Nat) := ∀ {P i t}, Flex a c i P → ¬Bad a c P →
    c-2<t → t<2*(c-1) → t%2=0 → Quiet a c P (a+t)


end
end NearPass.Index
