module

public import Init

@[expose] public section

namespace Cov

/-- Bit `x` records whether `x` is a submask of the complement of `a` on the first `n` labels.
    A free label duplicates the old block into the upper half. -/
def misses (a n : Nat) : Nat :=
  match n with
  | 0 => 1
  | n + 1 =>
    let m := misses a n
    if a.testBit n then m else m ||| (m <<< (2 ^ n))

private theorem misses_step {a x n : Nat} (h : (misses a (n+1)).testBit x = true) :
    (misses a n).testBit x = true ∨
    (a.testBit n = false ∧ 2^n ≤ x ∧ (misses a n).testBit (x - 2^n) = true) := by
  change (if a.testBit n then misses a n else
    misses a n ||| (misses a n <<< (2 ^ n))).testBit x = true at h
  by_cases ha : a.testBit n = true
  · rw [ite_eq_left ha] at h
    exact Or.inl h
  · rw [ite_eq_right ha, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.imp_right fun t => ⟨Bool.eq_false_iff.mpr ha, t⟩

private theorem misses_bound {a x n : Nat} (h : (misses a n).testBit x = true) :
    x < 2^n := by
  induction n generalizing x with
  | zero =>
    have hx : x = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    simp [hx]
  | succ n ih =>
    rw [Nat.pow_succ]
    rcases misses_step h with lo | ⟨_, _, hi⟩
    · have := ih (x := x) lo
      omega
    · have := ih (x := x - 2^n) hi
      omega

theorem misses_sound {a x n : Nat} (lt : x < 2^n) (h : (misses a n).testBit x = true) :
    ∀ i, i < n → x.testBit i = true → a.testBit i = false := by
  induction n generalizing x with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi hx
    rcases misses_step h with lo | ⟨ha, le, upper⟩
    · have small := misses_bound lo
      by_cases top : i = n
      · subst i
        rw [Nat.testBit_lt_two_pow small] at hx
        contradiction
      exact ih (x := x) small lo i (by omega) hx
    · by_cases top : i = n
      · subst i
        exact ha
      have lower : i < n := by omega
      rw [Nat.pow_succ] at lt
      apply ih (x := x - 2^n) (by omega) upper i lower
      rw [← Nat.testBit_two_pow_add_gt lower, Nat.add_sub_of_le le]
      exact hx

end Cov
