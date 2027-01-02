import EditCost
import CubicCover

/-! An obstruction for covers close to any one additive response system.
The blocks may be shared between rows, edited or discarded. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

private theorem ratio {r : ℕ} (pos : 0 < r) :
    2 ^ r * 24 ^ (18 * r) < 25 ^ (18 * r) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_lt_pow_left (by decide) pos.ne'

private theorem roomForSpan {r : ℕ} (pos : 0 < r) (len : 64 * r ≤ t) :
    64 * (2 ^ r + 1) ^ 2 * 2 ^ (3 * (18 * r)) ≤ 2 ^ t := by
  have h : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
    rw [pow_succ]; have : 0 < 2 ^ r := Nat.pow_pos (by decide); omega
  calc
    _ ≤ 2 ^ 6 * (2 ^ (r + 1)) ^ 2 * 2 ^ (3 * (18 * r)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h _))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

omit [DecidableEq N] [DecidableEq P] in
theorem shared {r : ℕ} (hp : Fintype.card P = 2 * k) (hn : Fintype.card N = 2 ^ t)
    (density : 8 * k ≤ 3 * 2 ^ t) (cap : t ≤ k) (pos : 0 < r) (len : 64 * r ≤ t)
    (cov : Covering F k t) (few : (L.edits F).card ≤ 2 ^ r) :
    2 * k * (2 ^ (t + 1) - 2) + 324 * (2 ^ t - 2 * k) * r ^ 3 ≤ 2 * k * F.card := by
  classical
  have sparse : k < 2 ^ (t - 1) := by
    rw [show t = t - 1 + 1 by omega, pow_succ] at density
    omega
  have H : L.Control F k t (18 * r) (2 ^ r) :=
    ⟨hp, hn, cap, by omega, ratio pos, roomForSpan pos len,
      (L.wrong_le hp hn (by omega) cap sparse cov).trans few, cov, few⟩
  have eq : (12 * r) ^ 3 = 1728 * r ^ 3 := by ring
  have cost := actualCost H (j := 12 * r) (by omega) (by rw [hn]; exact density)
  rw [eq] at cost
  nlinarith only [cost]

private theorem binaryRatio {g : ℕ} (hg : 3 ≤ g) :
    4 * g ≤ 3 * 2 ^ (g - 1) := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g hg ih =>
    rw [show g + 1 - 1 = g - 1 + 1 by omega, pow_succ]
    omega

omit [DecidableEq N] [DecidableEq P] in
theorem dyadicShared {m g r : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m) (pos : 0 < r)
    (len : 64 * r ≤ m + g - 1) (hp : Fintype.card P = g * 2 ^ m)
    (hn : Fintype.card N = 2 ^ (m + g - 1))
    (cov : Covering F (g * 2 ^ (m - 1)) (m + g - 1))
    (few : (L.edits F).card ≤ 2 ^ r) :
    g * (2 ^ (m + g) - 2) + 324 * (2 ^ (g - 1) - g) * r ^ 3 ≤ g * F.card := by
  have both : Fintype.card P = 2 * (g * 2 ^ (m - 1)) := by
    rw [hp, Nat.mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]
  have den : 8 * (g * 2 ^ (m - 1)) ≤ 3 * 2 ^ (m + g - 1) := by
    calc
      _ = 4 * (2 * (g * 2 ^ (m - 1))) := by ring
      _ ≤ _ := by
        rw [← both, hp, show m + g - 1 = g - 1 + m by omega, pow_add,
          ← Nat.mul_assoc, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (binaryRatio hg)
  have lo := L.shared both hn den (room hg hm) pos len cov few
  rw [Nat.sub_add_cancel (show 1 ≤ m + g by omega), ← both, hp,
    show m + g - 1 = g - 1 + m by omega, pow_add 2 (g - 1) m, ← Nat.sub_mul] at lo
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ m from Nat.pow_pos (by decide))
  nlinarith only [lo]

end System

end BinaryCover

/-! At an explicit scale the two constructions refer to the same class
of covers. The allowed number of edits is exponential in the strength. -/

namespace BinaryCover

theorem Nearby.lower {m g r b : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m)
    (pos : 0 < r) (len : 64 * r ≤ m + g - 1)
    (h : Nearby (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) b (2 ^ r)) :
    g * (2 ^ (m + g) - 2) + 324 * (2 ^ (g - 1) - g) * r ^ 3 ≤ g * b := by
  obtain ⟨P, N, fp, gn, fn, L, F, hp, hn, cov, le, few⟩ := h
  exact (L.dyadicShared hg hm pos len hp hn cov few).trans (Nat.mul_le_mul_left _ le)

private theorem largePower {u : ℕ} (hu : 40 ≤ u) :
    4 * (128 * (u + 1)) ^ 3 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    have h : 4 * (128 * (u + 1 + 1)) ≤ 5 * (128 * (u + 1)) := by omega
    have h' := Nat.pow_le_pow_left h 3
    rw [mul_pow 4, mul_pow 5, show 4 ^ 3 = 64 from rfl, show 5 ^ 3 = 125 from rfl] at h'
    rw [pow_succ 2]
    omega

private theorem fits {r g t : ℕ} (low : g + 40 ≤ r) (sm : 2 * g ≤ r)
    (hi : t < 64 * (r + 1)) :
    4 * 2 ^ (g - 1) * t ^ 3 ≤ 2 ^ r := by
  have hw : t ≤ 128 * (r - g + 1) := by omega
  calc
    _ ≤ 2 ^ g * (4 * (128 * (r - g + 1)) ^ 3) := by
      rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ g) _]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ ≤ 2 ^ g * 2 ^ (r - g) := Nat.mul_le_mul_left _ (largePower (by omega))
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (show g ≤ r by omega)]

theorem construction {m g a r : ℕ} (hg : 3 ≤ g) (ha : 2 ^ a ∣ g)
    (low : g + 40 ≤ r) (sm : 2 * g ≤ r) (len : 64 * r ≤ m + g - 1)
    (hi : m + g - 1 < 64 * (r + 1)) :
    ∃ E : ℕ, g * E < 4 * (2 ^ (g - 1) - 2 ^ a) * (m + g - 1) ^ 3 ∧
      Nearby (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) (2 ^ (m + g) - 2 + E) (2 ^ r) := by
  obtain ⟨E, plan, cost, _⟩ := dyadic hg (show g + 3 ≤ m by omega) ha
  have bound : 3 * E ≤ 2 ^ r := by
    calc
      _ ≤ g * E := Nat.mul_le_mul_right _ hg
      _ ≤ 4 * (2 ^ (g - 1) - 2 ^ a) * (m + g - 1) ^ 3 := cost.le
      _ ≤ 4 * 2 ^ (g - 1) * (m + g - 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := fits low sm hi
  obtain ⟨P, N, fp, gn, fn, L, F, hp, hn, cov, le, few⟩ := plan.near hg (by omega)
  exact ⟨E, cost, P, N, fp, gn, fn, L, F, hp, hn, cov, le, few.trans bound⟩

end BinaryCover
