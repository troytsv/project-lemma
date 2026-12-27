module

public import Lemma036.Pair

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

def sigma (m : ℕ) : ℚ := ∑ M ∈ m.divisors, 1 / (M:ℚ)

def weight (m : ℕ) : ℚ := ∑ M ∈ m.divisors, M.totient / (M:ℚ)^2

omit [NeZero m] in
theorem weight_le_sigma : weight m ≤ sigma m := by
  unfold weight sigma
  apply sum_le_sum
  intro M hM
  have hp := Nat.pos_of_mem_divisors hM
  have h : (M.totient : ℚ) ≤ M := by exact_mod_cast Nat.totient_le M
  field_simp
  exact h

theorem lag_count (j : ZMod m) {d : ℕ} (hd : d ∣ m) :
    #{l : ZMod m | lag j l = d} = (m/d).totient := by
  rw [Nat.totient_div_of_dvd hd]
  apply card_bij (fun l _ => (j-l).val)
  · intro l hl
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [Nat.gcd_comm]
    exact (mem_filter.mp hl).2
  · intro l₁ _ l₂ _ he
    simpa using congrArg (j - ·) (ZMod.val_injective m he)
  · intro y hy
    obtain ⟨h,yh⟩ := mem_filter.mp hy
    have hval : (j-(j-(y:ZMod m))).val = y := by
      rw [sub_sub_cancel, ZMod.val_natCast_of_lt (mem_range.mp h)]
    refine ⟨j-y,mem_filter.mpr ⟨mem_univ _,?_⟩,hval⟩
    rw [lag,hval,Nat.gcd_comm,yh]

theorem row_mass (j : ZMod m) :
    ∑ l, (lag j l : ℚ)^2 = (m:ℚ)^2 * weight m := by
  have H (d : ℕ) (hd : d ∈ m.divisors) :
      (∑ l ∈ univ.filter (fun l => lag j l = d), (lag j l : ℚ)^2) =
        (m:ℚ)^2 * (((m/d).totient : ℚ) / ((m/d : ℕ) : ℚ)^2) := by
    have hd' := Nat.dvd_of_mem_divisors hd
    rw [sum_congr (g := fun _ => (d : ℚ)^2) rfl (fun l hl => by rw [(mem_filter.mp hl).2]),
      sum_const, nsmul_eq_mul, lag_count j hd']
    have e : ((m/d : ℕ) : ℚ) * d = m := by exact_mod_cast Nat.div_mul_cancel hd'
    have hp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd') (NeZero.pos m)
    field_simp
    rw [← e]
    ring
  rw [← sum_fiberwise_of_maps_to (g := lag j) (t := m.divisors)
    (fun l _ => Nat.mem_divisors.mpr ⟨lag_dvd j l,NeZero.ne m⟩)]
  unfold weight
  rw [← Nat.sum_div_divisors m (fun M => (M.totient : ℚ) / (M:ℚ)^2), mul_sum]
  exact sum_congr rfl H

end LatinGrid

