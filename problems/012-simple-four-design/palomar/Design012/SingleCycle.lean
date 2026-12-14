module

public import Std

@[expose] public section

namespace Design13

/-- Positions 0–4 form the moving cycle. Positions 5–12 are fixed. -/
def rotate (m : Nat) : Nat := m / 32 * 32 + m % 16 * 2 + m % 32 / 16

def representative : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => min m (representative n (rotate m))

theorem invariant_rep (b : Nat → Bool) (hb : ∀ m, b (rotate m) = b m)
    (n m : Nat) : b (representative n m) = b m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [representative]
    by_cases h : m ≤ representative n (rotate m)
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h), ih, hb]

/-- All six-subsets containing a four-subset, as 13-bit masks. -/
def completions (q : Nat) : List Nat :=
  (List.range 13).flatMap fun i => (List.range 13).filterMap fun j =>
    if i < j && !q.testBit i && !q.testBit j then some (q + 2^i + 2^j) else none

def IsDesign (b : Nat → Bool) : Prop := ∀ q, q < 8192 →
  ((List.range 13).filter q.testBit).length = 4 →
  ((completions q).map (fun s => (b s).toNat)).sum = 6

def row (b : Nat → Bool) (q : Nat) : Nat :=
  (((completions q).map (representative 4)).map (fun s => (b s).toNat)).sum

theorem row_eq (b : Nat → Bool) (hd : IsDesign b) (hb : ∀ m, b (rotate m) = b m)
    (q : Nat) (h0 : q < 8192) (h4 : ((List.range 13).filter q.testBit).length = 4) :
    row b q = 6 := by
  simpa [row, List.map_map, Function.comp_def, invariant_rep b hb] using hd q h0 h4

theorem three_equal (shared : Nat) (a b c d e f : Bool)
    (h1 : (shared+a.toNat+b.toNat+c.toNat)%5 = 1)
    (h2 : (shared+d.toNat+e.toNat+f.toNat)%5 = 1) :
    a.toNat+b.toNat+c.toNat = d.toNat+e.toNat+f.toNat := by
  have := Bool.toNat_le a
  have := Bool.toNat_le b
  have := Bool.toNat_le c
  have := Bool.toNat_le d
  have := Bool.toNat_le e
  have := Bool.toNat_le f
  omega

theorem one_equal (a b c d e f g h : Nat)
    (h1 : a+b+c = e+f+g) (h2 : a+b+d = e+f+h)
    (h3 : a+c+d = e+g+h) (h4 : b+c+d = f+g+h) : a=e := by omega

end Design13
