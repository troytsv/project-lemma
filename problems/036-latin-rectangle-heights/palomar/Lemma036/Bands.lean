module

public import Lemma036.Classes
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

/-- Empty intervals and adjacent intervals are allowed. -/
def TwoBands (S : Finset (ZMod m)) : Prop :=
  ∃ a b c e, a ≤ b ∧ b ≤ c ∧ c ≤ e ∧ e ≤ m ∧ S = band m a b ∪ band m c e

def centered (S : Finset (ZMod m)) (x : ZMod m) : ℚ :=
  (if x ∈ S then 1 else 0) - (#S : ℚ) / m

def dev (S : Finset (ZMod m)) (d r : ℕ) : ℚ :=
  ∑ x ∈ slice univ d r, centered S x

theorem sum_centered (S : Finset (ZMod m)) :
    ∑ x, centered S x = 0 := by
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [centered, sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

theorem dev_eq (S : Finset (ZMod m)) {d r : ℕ} (hd : d ∣ m) (hr : r < d) :
    dev S d r = (#(slice S d r) : ℚ) - #S / (d : ℚ) := by
  have h : ((m/d : ℕ) : ℚ) * d = m := by exact_mod_cast Nat.div_mul_cancel hd
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hp : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hf : {x ∈ slice (univ : Finset (ZMod m)) d r | x ∈ S} = slice S d r := by
    ext; simp [slice, and_comm]
  simp only [dev, centered, sum_sub_distrib, sum_boole, hf, sum_const, nsmul_eq_mul,
    card_slice hd hr]
  congr 1
  field_simp
  linear_combination (#S : ℚ) * h

theorem interval_remainders {a b d r : ℕ} (hab : a ≤ b) (hb : b ≤ m) (hr : r < d) :
    d * #(slice (band m a b) d r) + (b + (d-1-r)) % d =
      #(band m a b) + (a + (d-1-r)) % d := by
  rw [slice_band hb, card_band hb]
  have h := congrArg (d * ·) (count_interval hab hr)
  rw [Nat.mul_add] at h
  have ha := Nat.mod_add_div (a + (d-1-r)) d
  have hb' := Nat.mod_add_div (b + (d-1-r)) d
  omega

theorem interval_dev {a b d r : ℕ} (hab : a ≤ b) (hb : b ≤ m) (hd : d ∣ m) (hr : r < d) :
    |dev (band m a b) d r| ≤ 1 := by
  have hp : 0 < d := by omega
  have hp' : 0 < (d : ℚ) := by exact_mod_cast hp
  have low : #(band m a b) ≤ d * #(slice (band m a b) d r) + d := by
    have h := interval_remainders hab hb hr
    have hl := Nat.mod_lt (b+(d-1-r)) hp
    omega
  have high : d * #(slice (band m a b) d r) ≤ #(band m a b) + d := by
    have h := interval_remainders hab hb hr
    have hl := Nat.mod_lt (a+(d-1-r)) hp
    omega
  rw [dev_eq _ hd hr]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add']
  constructor
  · rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hp']
    have e : (#(band m a b) : ℚ) ≤ d * (#(slice (band m a b) d r) : ℚ) + d :=
      by exact_mod_cast low
    linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hp']
    have e : (d : ℚ) * #(slice (band m a b) d r) ≤ #(band m a b) + (d : ℚ) :=
      by exact_mod_cast high
    linarith

theorem dev_add {S T : Finset (ZMod m)} (hst : Disjoint S T) {d r : ℕ}
    (hd : d ∣ m) (hr : r < d) :
    dev (S ∪ T) d r = dev S d r + dev T d r := by
  have hf : slice (S ∪ T) d r = slice S d r ∪ slice T d r := filter_union _ _ _
  have hf' : Disjoint (slice S d r) (slice T d r) :=
    hst.mono (filter_subset _ _) (filter_subset _ _)
  rw [dev_eq _ hd hr, dev_eq _ hd hr, dev_eq _ hd hr, hf,
    card_union_of_disjoint hst, card_union_of_disjoint hf', Nat.cast_add, Nat.cast_add]
  ring

theorem dev_bound {S : Finset (ZMod m)} (hS : TwoBands S) {d r : ℕ}
    (hd : d ∣ m) (hr : r < d) : |dev S d r| ≤ 2 := by
  obtain ⟨a,b,c,e,hab,hbc,hce,hem,rfl⟩ := hS
  have h : Disjoint (band m a b) (band m c e) := by
    rw [disjoint_left]
    simp only [band, mem_filter, mem_univ, true_and]
    omega
  rw [dev_add h hd hr]
  exact (abs_add_le _ _).trans (by
    linarith [interval_dev hab (hbc.trans (hce.trans hem)) hd hr, interval_dev hce hem hd hr])

end LatinGrid

