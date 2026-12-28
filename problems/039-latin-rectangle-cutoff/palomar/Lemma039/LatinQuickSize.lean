module

public import Lemma039.LatinQuickBase

@[expose] public section

namespace LatinQuick

/-- The least natural number whose square covers the requested size. -/
def ceilRoot (s : ℕ) : ℕ := if s = 0 then 0 else Nat.sqrt (s - 1) + 1

theorem root_le_sq (s : ℕ) : s ≤ (ceilRoot s)^2 := by
  cases s with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [ceilRoot, ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.pow_two]
    exact Nat.lt_succ_sqrt m

theorem root_min {s d : ℕ} (h : s ≤ d^2) : ceilRoot s ≤ d := by
  cases s with
  | zero =>
    rw [ceilRoot, ite_eq_left rfl]
    exact Nat.zero_le d
  | succ m =>
    rw [ceilRoot, ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
    rw [Nat.pow_two] at h
    exact Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt (Nat.sqrt_le m) h)

theorem root_upper {s : ℕ} (h : 0 < s) : (ceilRoot s)^2 ≤ 4*s := by
  cases s with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m =>
    have hsq := Nat.sqrt_le m
    have hlin := Nat.le_trans (Nat.le_mul_self _) hsq
    rw [ceilRoot, ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, Nat.pow_two,
      Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

theorem count_room {N k p L : ℕ} (hL : 4 ≤ L) (hp : p ≤ 2^L)
    (hk : k ≤ p^2) (hN : N < p^2) : 16*k*(N+1) ≤ 2^(6*L) := by
  have hp2 : p^2 ≤ 2^(L*2) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hp 2
  have hw : N+1 ≤ 2^(L*2) := Nat.le_trans hN hp2
  calc
    16*k*(N+1) ≤ 2^4 * 2^(L*2) * 2^(L*2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 (hk.trans hp2)) hw
    _ = 2^(4 + L*2 + L*2) := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ 2^(6*L) := Nat.pow_le_pow_right (by decide) (by omega)

theorem prefix_room {s p L : ℕ} (hL : 4 ≤ L) (hs : s ≤ p) :
    ceilRoot s * (22+6*L) ≤ 12*(L*ceilRoot p) := by
  calc
    ceilRoot s * (22+6*L) ≤ ceilRoot p * (12*L) :=
      Nat.mul_le_mul (root_min (hs.trans (root_le_sq p))) (by omega)
    _ = 12*(L*ceilRoot p) := by rw [Nat.mul_comm (ceilRoot p), Nat.mul_assoc]

end LatinQuick
