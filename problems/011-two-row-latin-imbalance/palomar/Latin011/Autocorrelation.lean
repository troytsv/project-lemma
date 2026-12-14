module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace LatinShortfall

variable {G H I : Type*} [AddCommGroup G] [AddCommGroup H]
  [Fintype G] [Fintype H] [Fintype I]

def autocorr (w : G → ℚ) (t : G) : ℚ := ∑ a, w (a + t) * w a

private theorem autocorr_translate (w : G → ℚ) (x y : G) :
    autocorr w (x - y) = ∑ a, w (a + x) * w (a + y) := by
  rw [autocorr, ← Equiv.sum_comp (Equiv.addRight y) (fun a => w (a + (x - y)) * w a)]
  apply Finset.sum_congr rfl
  intro a _
  change w (a + y + (x - y)) * w (a + y) = _
  congr 2
  abel

theorem autocorr_neg (w : G → ℚ) (t : G) : autocorr w (-t) = autocorr w t := by
  calc
    autocorr w (-t) = ∑ a, w a * w (a + t) := by
      rw [← zero_sub t, autocorr_translate]
      simp only [add_zero]
    _ = autocorr w t := by simp only [autocorr, mul_comm]

theorem autocorr_product_nonneg (w : G → ℚ) (v : H → ℚ) (x : I → G) (y : I → H) :
    0 ≤ ∑ i, ∑ j, autocorr w (x i - x j) * autocorr v (y i - y j) := by
  let f (i j : I) (a : G) (b : H) :=
    (w (a + x i) * w (a + x j)) * (v (b + y i) * v (b + y j))
  have swap (i : I) : (∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ j, f i j a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  have reorder : (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    simp only [swap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  simp_rw [autocorr_translate, Finset.sum_mul, Finset.mul_sum]
  change 0 ≤ ∑ i, ∑ j, ∑ a, ∑ b, f i j a b
  rw [reorder]
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  calc
    0 ≤ (∑ i, w (a + x i) * v (b + y i)) ^ 2 := sq_nonneg _
    _ = ∑ i, ∑ j, f i j a b := by
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring

theorem autocorr_natAbs_sub {n : ℕ} [NeZero n] (w : ZMod n → ℚ) (x y : ℕ) :
    autocorr w ((x : ZMod n) - (y : ZMod n)) =
      autocorr w ((Int.natAbs ((x : ℤ) - (y : ℤ)) : ℕ) : ZMod n) := by
  rw [← Int.cast_natCast x, ← Int.cast_natCast y, ← Int.cast_sub]
  generalize (x : ℤ) - (y : ℤ) = t
  cases t with
  | ofNat t => simp
  | negSucc t =>
      change autocorr w ((-(Int.ofNat (t + 1)) : ℤ) : ZMod n) = autocorr w ((t + 1 : ℕ) : ZMod n)
      rw [Int.cast_neg, autocorr_neg]
      exact congrArg (autocorr w) (Int.cast_natCast (R := ZMod n) (t + 1))

private theorem val_finEquiv {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

theorem autocorr_sum_range {n : ℕ} [NeZero n] (w : ℕ → ℚ) (d : ℕ) :
    autocorr (fun r : ZMod n => w r.val) (d : ZMod n) =
      ∑ r ∈ Finset.range n, w r * w ((r + d) % n) := by
  unfold autocorr
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  change (∑ r : Fin n, w ((ZMod.finEquiv n r + (d : ZMod n)).val) * w ((ZMod.finEquiv n r).val)) = _
  simp only [ZMod.val_add, ZMod.val_natCast, val_finEquiv,
    Nat.add_mod_mod, mul_comm]
  exact Fin.sum_univ_eq_sum_range (fun r => w r * w ((r + d) % n)) n

def replicateWave {n q : ℕ} (w : ZMod n → ℚ) (r : ZMod (n * q)) : ℚ :=
  w ((r.val / q : ℕ) : ZMod n)

private theorem sum_zmod_product {n q : ℕ} [NeZero n] [NeZero q] (f : ZMod (n * q) → ℚ) :
    (∑ z, f z) = ∑ r : Fin q, ∑ i : Fin n, f ((r.val + q * i.val : ℕ) : ZMod (n * q)) := by
  let e := finProdFinEquiv.trans (ZMod.finEquiv (n * q)).toEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg f
  rw [← ZMod.natCast_zmod_val (e (i, r))]
  congr 1
  exact val_finEquiv _

theorem autocorr_replicate {n q : ℕ} [NeZero n] [NeZero q] (w : ZMod n → ℚ) (d : ℕ) :
    autocorr (replicateWave (q := q) w) (d : ZMod (n * q)) =
      (↑(q - d % q) : ℚ) * autocorr w ((d / q : ℕ) : ZMod n) +
        (↑(d % q) : ℚ) * autocorr w ((d / q + 1 : ℕ) : ZMod n) := by
  have qpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have rem_lt : d % q < q := Nat.mod_lt _ qpos
  have index (t : ℕ) : replicateWave (n := n) (q := q) w (t : ZMod (n * q)) =
      w ((t / q : ℕ) : ZMod n) := by
    simp only [replicateWave, ZMod.val_natCast, Nat.mod_mul_left_div_self]
    rw [← ZMod.val_natCast n (t / q), ZMod.natCast_zmod_val]
  have shift (r i : ℕ) (hr : r < q) :
      (r + q * i + d) / q = i + (d / q + if r < q - d % q then 0 else 1) := by
    have split : r + q * i + d = (r + d % q) + q * (i + d / q) := by
      rw [Nat.mul_add]
      have := Nat.mod_add_div d q
      omega
    rw [split, Nat.add_mul_div_left _ _ qpos]
    by_cases h : r < q - d % q
    · rw [ite_eq_left h, Nat.div_eq_of_lt (show r + d % q < q by omega)]
      omega
    · rw [ite_eq_right h, Nat.div_eq_of_lt_le (k := 1) (by simp; omega) (by simpa [two_mul] using
        (show r + d % q < q + q by omega))]
      omega
  have sum_slice (r : Fin q) :
      (∑ i : Fin n, replicateWave w (((r.val + q * i.val : ℕ) : ZMod (n * q)) + (d : ZMod (n * q))) *
        replicateWave w ((r.val + q * i.val : ℕ) : ZMod (n * q))) =
        if r.val < q - d % q then autocorr w ((d / q : ℕ) : ZMod n)
        else autocorr w ((d / q + 1 : ℕ) : ZMod n) := by
    have sum_fin (t : ℕ) : (∑ i : Fin n, w ((i.val + t : ℕ) : ZMod n) * w (i.val : ZMod n)) =
        autocorr w (t : ZMod n) := by
      unfold autocorr
      rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
      simp only [Nat.cast_add]
      apply Finset.sum_congr rfl
      intro i _
      change _ = w (ZMod.finEquiv n i + (t : ZMod n)) * w (ZMod.finEquiv n i)
      rw [← val_finEquiv i, ZMod.natCast_zmod_val]
    simp_rw [← Nat.cast_add, index, shift _ _ r.isLt, Nat.add_mul_div_left _ _ qpos,
      Nat.div_eq_of_lt r.isLt, zero_add]
    by_cases h : r.val < q - d % q
    · simpa only [ite_eq_left h, Nat.add_zero] using sum_fin (d / q)
    · simpa only [ite_eq_right h] using sum_fin (d / q + 1)
  nth_rw 1 [autocorr]
  nth_rw 1 [sum_zmod_product (n := n) (q := q)]
  simp_rw [sum_slice]
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < q - d % q then autocorr w ((d / q : ℕ) : ZMod n)
    else autocorr w ((d / q + 1 : ℕ) : ZMod n)) q]
  let k := q - d % q
  let l := d % q
  have sum_ite (a b : ℚ) : (∑ r ∈ Finset.range q, if r < k then a else b) =
      (k : ℚ) * a + (l : ℚ) * b := by
    have split : q = k + l := by dsimp [k, l]; omega
    nth_rw 1 [split]
    rw [Finset.sum_range_add]
    simp only [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.mp hi),
      Finset.sum_ite_of_false (fun i _ => Nat.not_lt.mpr (Nat.le_add_right k i)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact sum_ite _ _

end LatinShortfall
