module

public import Proof.Path

@[expose] public section

namespace Thin

open Zebra

/-- A single color in the middle band occupies at most the corresponding half of its area. -/
theorem color_capacity {r n a k : ℕ} (ha : a < 2)
    (f : Fin k → Cell (3*r+1) n) (hf : Function.Injective f)
    (mark : ∀ i, r ≤ (f i).1.val ∧ (f i).1.val ≤ 2*r)
    (same : ∀ i, ((f i).1.val+(f i).2.val+r)%2=a) :
    k ≤ ((r+1)*n+(1-a))/2 := by
  let y (i : Fin k) := (f i).1.val - r
  let x (i : Fin k) := (f i).2.val
  let col (i : Fin k) := if y i % 2 = 0 then x i else n - 1 - x i
  let rank (i : Fin k) := y i * n + col i
  have x_lt (i : Fin k) : x i < n := (f i).2.isLt
  have y_le (i : Fin k) : y i ≤ r := by
    have hi := (mark i).2
    dsimp [y]
    omega
  have col_lt (i : Fin k) : col i < n := by
    have hi := x_lt i
    by_cases he : y i % 2 = 0
    · simpa only [col, he, ite_true] using hi
    · simp only [col, he, ite_false]
      omega
  have rank_lower (i : Fin k) : y i * n ≤ rank i := Nat.le_add_right _ _
  have rank_upper (i : Fin k) : rank i < (y i + 1) * n := by
    have hi := col_lt i
    change y i * n + col i < (y i + 1) * n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have rank_color (i : Fin k) : rank i % 2 = a := by
    have hc : (y i + x i) % 2 = a := by
      have hi := (mark i).1
      have hsame := same i
      dsimp [y, x]
      omega
    rw [← hc]
    by_cases he : y i % 2 = 0
    · have hm : (y i * n) % 2 = 0 := by
        rw [Nat.mul_mod, he, Nat.zero_mul, Nat.zero_mod]
      change (y i * n + col i) % 2 = (y i + x i) % 2
      rw [show col i = x i by simp only [col, he, ite_true]]
      calc
        (y i * n + x i) % 2 = x i % 2 := by
          rw [Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod]
        _ = (y i + x i) % 2 := by
          rw [Nat.add_mod, he, Nat.zero_add, Nat.mod_mod]
    · have hsum : rank i + x i + 1 = (y i + 1) * n := by
        have hi := x_lt i
        change y i * n + col i + x i + 1 = (y i + 1) * n
        simp only [col, he, ite_false, Nat.add_mul, Nat.one_mul]
        omega
      have he' : (y i + 1) % 2 = 0 := by omega
      have hm : ((y i + 1) * n) % 2 = 0 := by
        rw [Nat.mul_mod, he', Nat.zero_mul, Nat.zero_mod]
      have hzero : (rank i + x i + 1) % 2 = 0 := by
        rw [hsum]
        exact hm
      omega
  have rank_inj : Function.Injective rank := by
    intro i j h
    have rows_lt (u v : Fin k) (hrow : y u < y v) : rank u < rank v :=
      (rank_upper u).trans_le
        ((Nat.mul_le_mul_right n (show y u + 1 ≤ y v by omega)).trans (rank_lower v))
    have hy : y i = y j := by
      rcases lt_trichotomy (y i) (y j) with hlt | heq | hgt
      · exact (ne_of_lt (rows_lt i j hlt) h).elim
      · exact heq
      · exact (ne_of_lt (rows_lt j i hgt) h.symm).elim
    have hcol : col i = col j := by
      have hm : y i * n = y j * n := congrArg (· * n) hy
      change y i * n + col i = y j * n + col j at h
      omega
    have hx : x i = x j := by
      by_cases he : y i % 2 = 0
      · have hj : y j % 2 = 0 := by rwa [← hy]
        simpa only [col, he, hj, ite_true] using hcol
      · have hj : y j % 2 ≠ 0 := by rwa [← hy]
        simp only [col, he, hj, ite_false] at hcol
        have hi := x_lt i
        have hj' := x_lt j
        omega
    apply hf
    apply Prod.ext
    · apply Fin.ext
      have hi := (mark i).1
      have hj := (mark j).1
      dsimp [y] at hy
      omega
    · exact Fin.ext hx
  have half_lt (i : Fin k) : rank i / 2 < ((r+1)*n+(1-a))/2 := by
    have hi : rank i < (r+1)*n := (rank_upper i).trans_le
      (Nat.mul_le_mul_right n (Nat.add_le_add_right (y_le i) 1))
    have hp := rank_color i
    by_cases h0 : a = 0
    · simp only [h0, Nat.sub_zero] at hp ⊢
      omega
    · have h1 : a = 1 := by omega
      simp only [h1, Nat.sub_self, Nat.add_zero] at hp ⊢
      omega
  let half (i : Fin k) : Fin (((r+1)*n+(1-a))/2) := ⟨rank i / 2, half_lt i⟩
  have half_inj : Function.Injective half := by
    intro i j h
    apply rank_inj
    have hv : rank i / 2 = rank j / 2 := congrArg Fin.val h
    have hi := rank_color i
    have hj := rank_color j
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective half half_inj

end Thin
