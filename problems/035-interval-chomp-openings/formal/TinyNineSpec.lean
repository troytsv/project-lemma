import TinyFiveSpec

namespace Interval.Crank
open Rotor (Form Fits cap clipped Cropped)

/-- Shift each column boundary seven places earlier.
    At offset nine these are precisely the surviving legal row indices. -/
def live (a q i : Nat) : Prop :=
  1≤q ∧ (3≤q ∨ 7≤i ∧ (q=1 → i+2≤a))

instance (a q i : Nat) : Decidable (live a q i) := by
  unfold live
  infer_instance

def Good (F : Form) (a k : Nat) (H : Nat → Nat) : Prop :=
  1 ≤ k ∧ k ≤ F.last ∧
  (∀ i, i < a → k ≤ H i ∧ H i ≤ k + 3) ∧
  (∀ i, i < a → live a (H i) i) ∧
  (∃ i, i < a ∧ H i = k ∧ (k = F.last → i + F.delay ≤ a)) ∧
  (∀ i j, i < j → j < a →
    (j + F.c ≤ a + i → H j ≤ H i + 1) ∧
    (i + F.c ≤ j → H i ≤ H j + 2))

def WordRule (F : Form) (a : Nat) (L : Nat → (Nat → Nat) → Prop) : Prop :=
  ∀ k H, Good F a k H →
    (L k H ↔ ¬∃ q i, 1 ≤ q ∧ q ≤ k + 2 ∧ i < a ∧
     live a q i ∧ q < H i ∧ L (min k q) (clipped F a q i H))

def Represents (_F : Form) (a : Nat) (s : Board) (H : Nat → Nat) : Prop :=
  ∀ q i, i < a →
    (s (q*a+i-7) ↔ live a q i ∧ q < H i)

end Interval.Crank
