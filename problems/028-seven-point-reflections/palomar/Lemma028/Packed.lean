module

public import Init.Data.BitVec.Bitblast
public import Mathlib.Tactic

@[expose] public section

namespace Packed019

def mark (x : ℕ) : ℕ := 2 ^ (6 * x)

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => mark x ||| pack xs

theorem pack_append (xs ys : List ℕ) : pack (xs ++ ys) = pack xs ||| pack ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack, ih, Nat.or_assoc]

private theorem marked_bit (xs : List ℕ) (x : ℕ) :
    (pack xs).testBit (6 * x) = decide (x ∈ xs) := by
  induction xs with
  | nil => simp [pack]
  | cons y ys ih =>
    have he : 6 * y = 6 * x ↔ x = y := by omega
    simp [pack, mark, Nat.testBit_two_pow, he, ih]

theorem contains_iff (xs : List ℕ) (x : ℕ) : (pack xs / mark x) % 2 = 1 ↔ x ∈ xs := by
  rw [mark, ← decide_eq_decide, ← Nat.testBit_eq_decide_div_mod_eq, marked_bit]

private theorem or_existing {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    mark x ||| pack xs = pack xs := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : 6 * x = i
  · subst i
    simp [mark, marked_bit, hx]
  · simp [mark, hi]

private theorem and_missing {xs : List ℕ} {x : ℕ} (hx : x ∉ xs) :
    mark x &&& pack xs = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : 6 * x = i
  · subst i
    simp [mark, marked_bit, hx]
  · simp [mark, hi]

private theorem add_eq_or {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  let w := a + b + 1
  have ha : a < 2 ^ w := lt_trans (by dsimp [w]; omega) Nat.lt_two_pow_self
  have hb : b < 2 ^ w := lt_trans (by dsimp [w]; omega) Nat.lt_two_pow_self
  have hVec : BitVec.ofNat w a &&& BitVec.ofNat w b = 0#w := by
    rw [← BitVec.ofNat_and, h]
  have he := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hVec)
  rw [BitVec.toNat_add_of_and_eq_zero hVec, BitVec.toNat_or] at he
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using he

private theorem mark_mod (x : ℕ) : mark x % 63 = 1 := by
  rw [mark, pow_mul, Nat.pow_mod]
  change 1 ^ x % 63 = 1
  simp

theorem pack_mod (xs : List ℕ) : pack xs % 63 = xs.toFinset.card % 63 := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack, List.toFinset_cons]
    by_cases hx : x ∈ xs
    · rw [or_existing hx, Finset.card_insert_of_mem (List.mem_toFinset.mpr hx), ih]
    · rw [← add_eq_or (and_missing hx),
        Finset.card_insert_of_notMem (fun h => hx (List.mem_toFinset.mp h))]
      calc
        (mark x + pack xs) % 63 = (mark x % 63 + pack xs % 63) % 63 := Nat.add_mod _ _ _
        _ = (xs.toFinset.card + 1) % 63 := by
          rw [mark_mod, ih, Nat.add_comm 1, Nat.mod_add_mod]

#print axioms Packed019.pack_mod
#print axioms Packed019.pack_append
#print axioms Packed019.contains_iff

end Packed019
