module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

/-- The ordinary half-open interval in the standard representatives. -/
def band (m a b : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun x => a ≤ x.val ∧ x.val < b

def slice (S : Finset (ZMod m)) (d r : ℕ) :=
  S.filter fun x => x.val % d = r

theorem band_zero : band m 0 m = univ := by
  ext x
  simp [band, ZMod.val_lt]

theorem card_band {a b : ℕ} (hb : b ≤ m) :
    #(band m a b) = b - a := by
  rw [← Nat.card_Ico]
  apply card_bij (fun x _ => x.val)
  · simp [band]
  · exact fun _ _ _ _ h => ZMod.val_injective m h
  · intro y hy
    rw [mem_Ico] at hy
    have h := ZMod.val_natCast_of_lt (hy.2.trans_le hb)
    exact ⟨↑y, by simp [band, h, hy], h⟩

theorem slice_band {a b : ℕ} (hb : b ≤ m) (d r : ℕ) :
    #(slice (band m a b) d r) = #{z ∈ Ico a b | z % d = r} := by
  apply card_bij (fun x _ => x.val)
  · simp [band, slice]
  · exact fun _ _ _ _ h => ZMod.val_injective m h
  · intro y hy
    rw [mem_filter,mem_Ico] at hy
    have h := ZMod.val_natCast_of_lt (hy.1.2.trans_le hb)
    exact ⟨↑y, by simp [band, slice, h, hy], h⟩

theorem count_prefix (n : ℕ) {d r : ℕ} (hr : r < d) :
    #{z ∈ range n | z % d = r} = (n + (d - 1 - r)) / d := by
  let t := d - 1 - r
  have ht : t < d := by unfold t; omega
  have step (z : ℕ) : d ∣ t + z + 1 ↔ z % d = r := by
    have E : t + r + 1 = d := by unfold t; omega
    rw [show t + z + 1 = z + (t + 1) by omega, ← Nat.modEq_zero_iff_dvd]
    have h : r + (t + 1) ≡ 0 [MOD d] := by
      rw [Nat.modEq_zero_iff_dvd, show r + (t+1) = d by omega]
    rw [← Nat.mod_eq_of_lt hr]
    exact ⟨fun g => Nat.ModEq.add_right_cancel' _ (g.trans h.symm),
           fun g => ((show z ≡ r [MOD d] from g).add_right _).trans h⟩
  rw [Nat.add_comm n, ← Nat.card_multiples, card_filter (fun e => d ∣ e + 1), sum_range_add]
  rw [← card_filter (fun e => d ∣ e + 1), Nat.card_multiples, Nat.div_eq_of_lt ht, Nat.zero_add]
  change _ = ∑ z ∈ range n, if d ∣ t + z + 1 then 1 else 0
  simp_rw [step, ← card_filter]

theorem count_interval {a b d r : ℕ} (hab : a ≤ b) (hr : r < d) :
    #{z ∈ Ico a b | z % d = r} + (a + (d-1-r)) / d = (b + (d-1-r)) / d := by
  rw [← count_prefix _ hr, ← count_prefix _ hr, Nat.add_comm]
  simp only [card_filter]
  exact sum_range_add_sum_Ico _ hab

theorem card_slice {d r : ℕ} (hd : d ∣ m) (hr : r < d) :
    #(slice (univ : Finset (ZMod m)) d r) = m / d := by
  rw [← band_zero, slice_band (le_refl m), Nat.Ico_zero_eq_range, count_prefix _ hr,
    Nat.add_div_of_dvd_right hd, Nat.div_eq_of_lt (show d - 1 - r < d by omega),
    Nat.add_zero]
end LatinGrid

