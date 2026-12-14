module

public import Std

@[expose] public section

namespace Normalized014

def copies (n w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => n ||| (copies n w k <<< w)

theorem copies_bit {n w i v k : Nat} (hv : v < k) (hb : n.testBit i = true) :
    (copies n w k).testBit (w*v+i) = true := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    cases v with
    | zero => simp [copies, hb]
    | succ v =>
      have hp := ih (v := v) (by omega)
      simp only [copies, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_succ]
      have hsub : w*v+w+i-w = w*v+i := by omega
      simp [show w ≤ w*v+w+i by omega, hsub, hp]

def maskOnes (w : Nat) := (1 <<< w)-1
theorem ones_bit {w i : Nat} (h : i < w) : (maskOnes w).testBit i = true := by
  simp [maskOnes, Nat.shiftLeft_eq, h]

def baseStripe (w v : Nat) := maskOnes w <<< (w*v)
theorem base_bit (v : Nat) {w i : Nat} (hi : i < w) :
    (baseStripe w v).testBit (w*v+i) = true := by
  simp [baseStripe, Nat.testBit_shiftLeft, ones_bit hi]

def digitStripe : Nat → Nat → Nat
  | 0, v => copies (copies (copies (copies (baseStripe 1 v) 11 11) 121 11) 1331 11) 14641 11
  | 1, v => copies (copies (copies (baseStripe 11 v) 121 11) 1331 11) 14641 11
  | 2, v => copies (copies (baseStripe 121 v) 1331 11) 14641 11
  | 3, v => copies (baseStripe 1331 v) 14641 11
  | _, v => baseStripe 14641 v

def memo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | 5 => f 5
  | 6 => f 6 | 7 => f 7 | 8 => f 8 | 9 => f 9 | 10 => f 10 | v => f v

theorem memo_eq (f : Nat → Nat) (v : Nat) : memo f v = f v := by
  unfold memo
  split <;> rfl

def byte5 (a b c d e : Nat) := 14641*e + (1331*d + (121*c + (11*b + a)))
def digit (x i : Nat) := x / 11^i % 11

theorem stripe_encoding (a b c d e : Fin 11) :
    let k := byte5 a b c d e
    (digitStripe 0 a).testBit k = true ∧
    (digitStripe 1 b).testBit k = true ∧
    (digitStripe 2 c).testBit k = true ∧
    (digitStripe 3 d).testBit k = true ∧
    (digitStripe 4 e).testBit k = true := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  simp only [byte5, digitStripe]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply copies_bit he
    apply copies_bit hd
    apply copies_bit hc
    apply copies_bit hb
    simpa using base_bit a (w := 1) (i := 0) (by decide)
  · apply copies_bit he
    apply copies_bit hd
    apply copies_bit hc
    exact base_bit b ha
  · apply copies_bit he
    apply copies_bit hd
    exact base_bit c (by omega)
  · apply copies_bit he
    exact base_bit d (by omega)
  · exact base_bit e (by omega)

end Normalized014
