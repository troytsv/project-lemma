import RowPairs

/-! Retain j choices at the end. The preceding two runs of j choices
each give one factor proportional to the relative excess. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

private theorem linear_part (b e j : ℕ) :
    (b + j * e) * b ^ j ≤ b * (b + e) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ (b + j * e) * b ^ j * (b + e) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (j * e ^ 2 * b ^ j)]
      _ ≤ b * (b + e) ^ j * (b + e) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ (b + e)]; ring

private theorem price {b e j m : ℕ} (pos : 0 < b)
    (h : (b + e) ^ (2 * j) * (j + 1) ≤ b ^ (2 * j) * m) :
    b ^ 2 + j ^ 3 * e ^ 2 ≤ b ^ 2 * m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2 * j) pos)
  have first : b ^ 2 + j ^ 3 * e ^ 2 ≤ (b + j * e) ^ 2 * (j + 1) := by
    nlinarith [Nat.zero_le (b ^ 2 * j), Nat.zero_le (b * e * j),
      Nat.zero_le (b * e * j ^ 2), Nat.zero_le (j ^ 2 * e ^ 2)]
  calc
    _ ≤ _ := Nat.mul_le_mul_right (b ^ (2 * j)) first
    _ = ((b + j * e) * b ^ j) ^ 2 * (j + 1) := by rw [Nat.mul_comm 2 j, pow_mul]; ring
    _ ≤ (b * (b + e) ^ j) ^ 2 * (j + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (linear_part b e j) _)
    _ = b ^ 2 * ((b + e) ^ (2 * j) * (j + 1)) := by rw [Nat.mul_comm 2 j, pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem heavyPrice {L : System P N} (H : L.Control F k t s D)
    {z : N × Bit} (hz : z.1 ≠ 0) {j e : ℕ} (limit : 3 * j ≤ 2 * s)
    (row : (L.row z).card = k + e) (heavy : k ≤ 32 * (D + 1) * e) :
    (2 * k) ^ 2 + j ^ 3 * e ^ 2 ≤ (2 * k) ^ 2 * (L.near F k z).card := by
  have pos := H.positive
  obtain ⟨T, fr, inc, width, pay⟩ := escapePrefix H hz
  have step (S : Finset P) (free : L.Free S) (small : S.card < T.card + 2 * j) :
      0 < (L.row z \ L.hull S).card ∧ ∀ B ∈ L.near F k z,
        (2 * k + e) * ((L.row z \ L.hull S) ∩ B).card ≤
          2 * k * (L.row z \ L.hull S).card := by
    have saved := (loss H free (by omega)).trans heavy
    have tiny : 2 * (L.hull S).card ≤ e := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 32 * (D + 1) by omega)
      calc
        _ = 64 * (D + 1) * (L.hull S).card := by ring
        _ ≤ _ := saved
    have total := card_sdiff_add_card_inter (L.row z) (L.hull S)
    have lost : (L.row z ∩ L.hull S).card ≤ (L.hull S).card := card_le_card inter_subset_right
    have haveSize : 2 * k + e ≤ 2 * (L.row z \ L.hull S).card := by omega
    refine ⟨by omega, ?_⟩
    intro B hb
    have cap : ((L.row z \ L.hull S) ∩ B).card ≤ k :=
      (card_le_card inter_subset_right).trans (H.cov.1 B (mem_filter.mp hb).1).le
    exact (Nat.mul_le_mul haveSize cap).trans (by apply le_of_eq; ring)
  obtain ⟨U, fu, tu, ua, size, bound⟩ := L.advance fr inc step
  have lo := retain H pay row heavy fu tu ua (j := j) (by omega)
  apply price (by omega)
  exact (Nat.mul_le_mul_left _ lo).trans (bound.trans (Nat.mul_le_mul_left _ (card_filter_le _ _)))

end System

end BinaryCover

/-! The small imbalances cannot account for most of the energy.
Write the cutoff and the estimate entirely over the naturals. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

def strong (k D : ℕ) (n : N) :=
  if k ≤ 32 * (D + 1) * overload k (L.val n) then overload k (L.val n) ^ 2 else 0

def weak (k D : ℕ) (n : N) := overload k (L.val n) ^ 2 - L.strong k D n

variable {L} (H : L.Control F k t s D)
include H

private theorem weakBound :
    12 * ∑ n ∈ univ.erase (0 : N), L.weak k D n ≤ k ^ 2 := by
  classical
  let W := (univ.erase (0 : N)).filter fun n => (L.row (n, 0)).card ≠ k
  have few : W.card ≤ D := by
    refine le_trans (card_le_card_of_injOn (fun n => (n, (0 : Bit))) ?_ ?_) H.wrong
    · intro n h
      obtain ⟨hne, bad⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(index_iff _).mpr (mem_erase.mp hne).1, bad⟩
    · exact fun _ _ _ _ h => congrArg Prod.fst h
  have rem : ∑ n ∈ univ.erase (0 : N), L.weak k D n = ∑ n ∈ W, L.weak k D n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hw
    have eq : (L.row (n, 0)).card = k := by
      by_contra he
      exact hw (mem_filter.mpr ⟨hn, he⟩)
    have ev := twoSides H n
    have ez : overload k (L.val n) = 0 := by
      change ((L.row (n, 0)).card - k) + ((L.row (n, 1)).card - k) = 0
      omega
    simp [weak, ez]
  have each (n : N) : (D + 1) * (12 * L.weak k D n) ≤ k ^ 2 := by
    unfold weak strong
    split
    · simp
    · rename_i small
      rw [Nat.sub_zero]
      have hi := Nat.pow_le_pow_left (le_of_not_ge small) 2
      rw [mul_pow, mul_pow] at hi
      have lo : 12 * (D + 1) ≤ 32 ^ 2 * (D + 1) ^ 2 := by nlinarith
      rw [← Nat.mul_assoc, Nat.mul_comm _ 12]
      exact (Nat.mul_le_mul_right _ lo).trans hi
  rw [rem, mul_sum]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D + 1 by omega)
  rw [mul_sum]
  exact (sum_le_sum fun n _ => each n).trans (by
    rw [sum_const, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega))

theorem strongEnergy (space : 8 * k ≤ 3 * Fintype.card N) :
    3 * (Fintype.card N - 2 * k) * k ≤ 8 * ∑ n ∈ univ.erase (0 : N), L.strong k D n := by
  have split (n : N) : overload k (L.val n) ^ 2 = L.weak k D n + L.strong k D n := by
    unfold weak strong
    split <;> omega
  have over : overload k (L.val 0) = k := by
    simp [overload, side, L.at_zero, H.hp, two_mul]
  have en := energy H.hp L.val L.add
  rw [← add_sum_erase _ _ (mem_univ (0 : N)), over] at en
  have sum : ∑ n ∈ univ.erase (0 : N), overload k (L.val n) ^ 2 =
      (∑ n ∈ univ.erase (0 : N), L.weak k D n) +
        ∑ n ∈ univ.erase (0 : N), L.strong k D n := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => split n
  rw [sum] at en
  have lo : 8 * k ^ 2 ≤ 3 * (Fintype.card N * k) := by
    simpa [sq, Nat.mul_assoc] using Nat.mul_le_mul_right k space
  have := weakBound H
  rw [Nat.mul_assoc, Nat.sub_mul, show 2 * k * k = 2 * k ^ 2 by ring]
  omega

end System

end BinaryCover

/-! Sum prices only over disjoint sets of actual blocks. -/

open Finset

namespace BinaryCover
namespace System

variable {P N : Type} [Fintype P] [DecidableEq P] [AddCommGroup N] [Fintype N]
    [DecidableEq N] {k t s D : ℕ} {F : Finset (Finset P)} (L : System P N)

variable {L} (H : L.Control F k t s D)
include H

private theorem pairPrice {j : ℕ} (limit : 3 * j ≤ 2 * s)
    (n : N) (hn : n ≠ 0) :
    (2 * k) ^ 2 * 2 + j ^ 3 * L.strong k D n ≤
      (2 * k) ^ 2 * ((L.near F k (n, 0)).card + (L.near F k (n, 1)).card) := by
  have size := twoSides H n
  have pick : ∃ u : Bit, (L.row (n, u)).card = k + overload k (L.val n) := by
    unfold overload
    change ∃ u : Bit, (L.row (n, u)).card = k +
      (((L.row (n, 0)).card - k) + ((L.row (n, 1)).card - k))
    by_cases hi : k ≤ (L.row (n, 0)).card
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  have h₀ := Nat.mul_le_mul_left ((2 * k) ^ 2) (near_pos H (z := (n, 0)) hn)
  have h₁ := Nat.mul_le_mul_left ((2 * k) ^ 2) (near_pos H (z := (n, 1)) hn)
  rw [Nat.mul_add]
  unfold strong
  split
  · rename_i high
    obtain ⟨u, hu⟩ := pick
    have big := heavyPrice H (z := (n, u)) hn limit hu high
    rcases (show ∀ u : Bit, u = 0 ∨ u = 1 by decide) u with rfl | rfl <;> omega
  · rw [mul_zero]; omega

theorem actualCost {j : ℕ} (limit : 3 * j ≤ 2 * s)
    (density : 8 * k ≤ 3 * Fintype.card N) :
    32 * k * (2 ^ (t + 1) - 2) + 3 * j ^ 3 * (2 ^ t - 2 * k) ≤ 32 * k * F.card := by
  have total := packing H
  rw [totalPrice (fun z => (L.near F k z).card)] at total
  have hi : (2 * k) ^ 2 * (2 ^ (t + 1) - 2) +
      j ^ 3 * (∑ n ∈ univ.erase (0 : N), L.strong k D n) ≤ (2 * k) ^ 2 * F.card := by
    have h := sum_le_sum (s := univ.erase (0 : N))
      (fun n hn => pairPrice H limit n (mem_erase.mp hn).1)
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_erase_of_mem (mem_univ _),
      card_univ, H.hn, ← mul_sum, ← mul_sum] at h
    rw [pow_succ 2 t]
    have eq : (2 * k) ^ 2 * (2 ^ t * 2 - 2) = (2 ^ t - 1) * ((2 * k) ^ 2 * 2) := by
      rw [show 2 ^ t * 2 - 2 = (2 ^ t - 1) * 2 by rw [Nat.sub_mul, one_mul]]
      ring
    rw [eq]
    exact h.trans (Nat.mul_le_mul_left _ total)
  have force := Nat.mul_le_mul_left (j ^ 3) (strongEnergy H density)
  rw [H.hn] at force
  apply Nat.le_of_mul_le_mul_left _ H.positive
  nlinarith only [hi, force]

end System

end BinaryCover
