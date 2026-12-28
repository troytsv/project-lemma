module

public import Lemma039.LatinBTCore
public import Lemma039.Pair

@[expose] public section

open Finset
namespace LatinBetween

theorem wt_index {m : ℕ} [NeZero m] (w : ZMod m) : ord w - 1 + 1 = ord w := by
  apply Nat.sub_add_cancel
  exact Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_right w.val m))
    (Nat.gcd_pos_of_pos_right w.val (NeZero.pos m))

/-- Exact order a implies membership in the kernel of multiplication by a. -/
theorem wt_card (m : ℕ) [NeZero m] (i : ℕ) :
    #{w : ZMod m | ord w - 1 = i} ≤ i + 1 := by
  let a := i + 1
  calc
    _ ≤ #{w : ZMod m | (a : ZMod m) * w = 0} := by
      apply card_le_card
      intro w hw
      have ho : addOrderOf w = ord w := by
        simpa only [ord, ZMod.natCast_zmod_val, Nat.gcd_comm m] using
          ZMod.addOrderOf_coe w.val (NeZero.ne m)
      have he : addOrderOf w = a := by
        rw [ho, ← wt_index w, (mem_filter.mp hw).2]
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact dvd_of_eq he
    _ ≤ i + 1 := by
      rw [LatinGrid.slopes, ZMod.val_zero, ite_eq_left (dvd_zero _), ZMod.val_natCast,
        Nat.ModEq.gcd_eq (show a % m ≡ a [MOD m] from Nat.mod_mod _ _)]
      exact Nat.le_of_dvd (Nat.succ_pos i) (Nat.gcd_dvd_left _ _)

theorem wt_step {x : ℝ} (hx : 1 ≤ x) :
    x * (1 / x^4) ≤ -(2 / (x+1)) - -(2 / x) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  calc
    _ = 1 / x^3 := by
      rw [← mul_div_assoc, show x^4 = x * x^3 by ring, mul_div_mul_left _ _ hp.ne']
    _ ≤ 2 / (x * (x + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h : x + 1 ≤ 2*x^2 := by nlinarith [sq_nonneg (x-1)]
      linarith only [mul_le_mul_of_nonneg_left h hp.le]
    _ = _ := by field_simp; ring

/-- This includes the zero residue with weight one, even for the trivial group. -/
theorem weight_sum (m : ℕ) [NeZero m] :
    (∑ w : ZMod m, 1 / (ord w : ℝ)^4) ≤ 2 := by
  have hmem : ∀ w ∈ (univ : Finset (ZMod m)), ord w - 1 ∈ range m := by
    intro w _
    rw [mem_range]
    have h : ord w ≤ m := Nat.div_le_self _ _
    have e := wt_index w
    omega
  rw [← sum_fiberwise_of_maps_to hmem (fun w => 1 / (ord w : ℝ)^4)]
  let g (i : ℕ) := -(2 / ((i : ℝ) + 1))
  calc
    _ ≤ ∑ i ∈ range m, (g (i+1) - g i) := by
      apply sum_le_sum
      intro i _
      have hw (w : ZMod m) (h : w ∈ univ.filter (fun w : ZMod m => ord w - 1 = i)) :
          1 / (ord w : ℝ)^4 = 1 / ((i : ℝ) + 1)^4 := by
        rw [← wt_index w, (mem_filter.mp h).2, Nat.cast_add, Nat.cast_one]
      rw [sum_congr (g := fun _ => 1 / ((i : ℝ) + 1)^4) rfl hw, sum_const, nsmul_eq_mul]
      have hc : (#{w : ZMod m | ord w - 1 = i} : ℝ) ≤ (i : ℝ) + 1 := by
        exact_mod_cast wt_card m i
      simp only [g, Nat.cast_add, Nat.cast_one]
      refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
      exact wt_step (by linarith [Nat.cast_nonneg (α := ℝ) i])
    _ = g m - g 0 := sum_range_sub g m
    _ ≤ 2 := by
      have hn : g m ≤ 0 := neg_nonpos.mpr (by positivity)
      have h0 : g 0 = -2 := by norm_num [g]
      linarith

end LatinBetween
