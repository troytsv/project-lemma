import NearLineMiddleSwitchTrace
import NearLineMiddleAnchorExtSpec
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def Run (P : Board) (l r : Nat) := ∃ d, Trace P l r d

def Tail (a c : Nat) (P : Board) (u : Nat) :=
  (c-5≤u ∧ ∀ z,3*a+u<z → z<3*a+(c-2) → ¬P z) ∨
  (u%2=1 ∧ u≤c-7 ∧ ¬P (3*a+(u+1)) ∧ P (3*a+(u+2)))

structure Court (a c q : Nat) (P : Board) extends Frame a c P where
  lo : 1≤q
  hi : q<c-2
  odd : q%2=1
  row : ∀ i,i<a → (P (a+i) ↔ i≠c-1 ∧ i≠c-1+q)
  zone : ∀ z, 2*a≤z → z<3*a → (P z ↔ z<2*a+(c-1))
  roof : ∀ z, 3*a≤z → P z → z<3*a+(c-2)
  live : pop P (3*a) (3*a+(c-2))%2=1
  reserve : ∃ u,u<c-2 ∧ P (3*a+u) ∧ Run P (3*a) (3*a+u) ∧ Tail a c P u

def Law (a c : Nat) := ∀ {q P}, Court a c q P → Loss a c off P
end
end NearPass.Anchor.Reserve
