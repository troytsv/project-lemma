import NearLineMiddlePassFlexZeroSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def Ready (a c : Nat) (P : Board) :=
  P (3*a+(c-4)) ∨ ¬pairs P (3*a+2) (3*a+(c-4))

def Dawn (a c : Nat) (P : Board) := ∃ h,3*a+(c-8)≤h ∧ Switch.Trace P (3*a) h 3

def IsleFour (a c : Nat) := ∀ {i P}, Four a c i P → i<a-4 → Dawn a c P →
    weight a c P%2=0 → Ready a c P → ¬Bad a c P → Loss a c off P

structure IsleSix (a c i : Nat) (P : Board) : Prop extends Flex a c i P where
  short : i<a-4
  blank : ¬P (3*a-3)
  y : P (3*a-2)
  x : P (3*a-1)


end
end NearPass.Index
