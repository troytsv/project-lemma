import Silence

namespace Interval.Rotor

structure Form where
  c : Nat
  head : Nat
  tail : Nat
  last : Nat
  delay : Nat
  lower : 2 ≤ c
  left : c ≤ head
  right : c ≤ tail
  delayPos : 1 ≤ delay
  delayBound : delay ≤ tail

def Fits (F : Form) (a : Nat) : Prop :=
  2*F.c ≤ a ∧ F.head+F.tail ≤ a ∧ a%2 = (F.head+F.tail)%2

def cap (F : Form) (a i j : Nat) : Nat :=
  if j=i then 0 else if j<i then (if i-j≤F.c-1 then 3 else 2)
  else (if a+i≤j+(F.c-1) then 2 else 1)

def Good (F : Form) (a k : Nat) (H : Nat → Nat) : Prop :=
  1 ≤ k ∧ k ≤ F.last ∧
  (∀ i, i < a → k ≤ H i ∧ H i ≤ k + 3) ∧
  (∀ i, i < a → (k = 1 → a ≤ i + (F.c-1) → H i ≥ 2)) ∧
  (∃ i, i < a ∧ H i = k ∧ (k = F.last → i + F.delay ≤ a)) ∧
  (∀ i j, i < j → j < a →
    (j + F.c ≤ a + i → H j ≤ H i + 1) ∧
    (i + F.c ≤ j → H i ≤ H j + 2))

def clipped (F : Form) (a q i : Nat) (H : Nat → Nat) (j : Nat) : Nat :=
  min (H j) (q + cap F a i j)

def WordRule (F : Form) (a : Nat) (L : Nat → (Nat → Nat) → Prop) : Prop :=
  ∀ k H, Good F a k H →
    (L k H ↔ ¬∃ q i, 1 ≤ q ∧ q ≤ k + 2 ∧ i < a ∧
     (q = 1 → i + F.c ≤ a) ∧ q < H i ∧ L (min k q) (clipped F a q i H))

def Represents (F : Form) (a : Nat) (s : Board) (H : Nat → Nat) : Prop :=
  ∀ q i, i < a →
    (s (q*a+i) ↔ 1 ≤ q ∧ (q = 1 → i + F.c ≤ a) ∧ q < H i)

def Cropped (F : Form) (a k i b t : Nat) (H : Nat → Nat) : Prop :=
  ∀ j, j < a →
    (j < i → 0 < H j-k) ∧
    (min (cap F a i j) (b-k + if j<t then 1 else 0) ≤ H j-k) ∧
    H j-k ≤ cap F a i j

end Interval.Rotor
