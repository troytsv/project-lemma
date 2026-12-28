module

public import Lemma040.Column

@[expose] public section

namespace Column

/-- All subset sums in fields of width 20, each with the same offset.
The first list entry labels the highest bit. -/
def spread (p : List Nat) (a : Nat) := pack p + a * ones p.length

theorem spread_cons (p : Nat) (ps : List Nat) (a : Nat) :
    spread (p :: ps) a =
      2 ^ width ps.length * spread ps (a + p) + spread ps a := by
  simp only [spread, pack, List.length_cons, ones, Nat.shiftLeft_eq,
    Nat.left_distrib, Nat.right_distrib, Nat.mul_assoc]
  ac_rfl

theorem width_succ (n : Nat) : width (n+1) = width n + width n := by
  simp only [width, Nat.pow_succ, Nat.mul_two, Nat.left_distrib]

/-- Carry does not spill across the midpoint, at any depth. -/
theorem spread_lt (ps : List Nat) (a : Nat) (h : a + ps.sum < 2^20) :
    spread ps a < 2 ^ width ps.length := by
  induction ps generalizing a with
  | nil => simpa [spread, pack, ones, width] using h
  | cons p ps ih =>
    rw [List.sum_cons] at h
    have lo := ih a (by omega)
    have hi := ih (a+p) (by omega)
    rw [spread_cons, List.length_cons, width_succ, Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lo _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)

theorem tally_bit (ps : List Nat) (x n : Nat) (hn : ps.length ≤ n) :
    tally (2^n+x) ps = tally x ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons] at hn
    rw [tally, tally, ih (by omega), Nat.testBit_two_pow_add_gt (by omega)]

def index (x : Nat) := 20*x+19

/-- The guard bit in field x reads exactly the price of the subset with mask x. -/
theorem read_spread (ps : List Nat) (a x : Nat) (h : a + ps.sum < 2^20)
    (hx : x < 2^ps.length) :
    (spread ps a).testBit (index x) = (a + tally x ps).testBit 19 := by
  induction ps generalizing a x with
  | nil =>
    have : x = 0 := by simpa using hx
    simp [this, spread, index, pack, ones, tally]
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ] at hx
    rw [List.sum_cons] at h
    have lo := spread_lt ps a (by omega)
    rw [spread_cons, Nat.testBit_two_pow_mul_add _ lo, tally]
    by_cases hlt : x < 2^ps.length
    · have lt : index x < width ps.length := by unfold index width; omega
      rw [ite_eq_left lt, Nat.testBit_lt_two_pow hlt, ih a x (by omega) hlt]
      simp
    · let y := x-2^ps.length
      have hy : y < 2^ps.length := by unfold y; omega
      have e : x = 2^ps.length + y := by unfold y; omega
      have ge : ¬ index x < width ps.length := by unfold index width; omega
      have diff : index x - width ps.length = index y := by unfold index width y; omega
      rw [ite_eq_right ge, diff, ih (a+p) y (by omega) hy, e, tally_bit ps y _ (Nat.le_refl _),
        Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy]
      simp only [Bool.not_false, ite_true]
      rw [Nat.add_assoc, Nat.add_comm p]

theorem flag (p : List Nat) (d x : Nat) (hp : p.length = 16) (hx : x < 2^16)
    (hs : p.sum < half) (hd : d ≤ half) :
    (flags p d).testBit (index x) = true ↔ d ≤ cost p x := by
  unfold flags cost
  have len : p.reverse.length = 16 := by simp [hp]
  have cap : half - d + p.reverse.sum < 2^20 := by
    rw [List.sum_reverse]; unfold half at *; omega
  rw [← len, ← spread, read_spread _ _ _ cap (by rwa [len])]
  have upper : tally x p.reverse ≤ p.reverse.sum := by
    generalize p.reverse = ps
    induction ps with
    | nil => simp [tally]
    | cons a ps ih => rw [tally, List.sum_cons]; split <;> omega
  unfold half at *
  constructor
  · intro h
    have := Nat.ge_two_pow_of_testBit h
    omega
  · intro h
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt <;> omega

end Column
