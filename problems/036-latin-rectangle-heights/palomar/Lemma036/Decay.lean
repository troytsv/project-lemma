module

public import Lemma036.Growth

@[expose] public section

open Finset
namespace LatinGrid

def costBit (s : ℕ) := 1 / (2:ℚ)^(12*s)

theorem bit_pos (s : ℕ) : 0 < costBit s := by unfold costBit; positivity

theorem bit_budget {n s : ℕ} (hs : 0 < s) (hn : n ≤ s^2) :
    4*(n:ℚ)*n*costBit s ≤ 1/4 := by
  have sm : (s:ℚ) ≤ 2^s := by exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le
  have nm : (n:ℚ) ≤ 2^(2*s) := by
    rw [Nat.mul_comm, pow_mul]
    exact (show (n:ℚ) ≤ s^2 by exact_mod_cast hn).trans
      (pow_le_pow_left₀ (by positivity) sm _)
  unfold costBit
  rw [← mul_div_assoc,mul_one, div_le_div_iff₀ (by positivity) (by decide)]
  calc
    _ = (2:ℚ)^4 * (n*n : ℚ) := by ring
    _ ≤ (2:ℚ)^4 * (2^(2*s)*2^(2*s)) := by gcongr
    _ ≤ _ := by
      rw [← pow_add, ← pow_add,one_mul]
      exact pow_le_pow_right₀ (by decide) (by omega)

theorem odds_any {α ι : Type} [Fintype α] [Fintype ι]
    (P : ι → α → Prop) {r : ℚ} (h : ∀ i, odds (P i) ≤ r) :
    odds (fun a => ∃ i, P i a) ≤ (Fintype.card ι:ℚ) * r := by
  have u := odds_union univ P
  simp only [mem_univ,true_and] at u
  exact u.trans ((sum_le_sum (s:=univ) fun i _ => h i).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

theorem decay {d T r L : ℕ} (hd : 0 < d) (f : ι → α → ℕ) (hf : ∀ i u, f i u ≤ d)
    (hv : 9*(∑ i, variance (fun u => (f i u:ℚ))) ≤ T*(d:ℚ)^2)
    {P : (ι → α) → Prop}
    (h : (∀ g, P g →
        avg (fun g => (ntotal f g:ℚ)) + ((d*(2*(T+1)+r)+L : ℕ) : ℚ) ≤ ntotal f g) ∨
      (∀ g, P g →
        (ntotal f g:ℚ) + ((d*(2*(T+1)+r)+L : ℕ) : ℚ) ≤ avg (fun g => (ntotal f g:ℚ)))) :
    odds P ≤ (1/(2:ℚ)^r) * (1 / scaleUp d ^ L) := by
  have hp := scale_pos d
  have hh : odds P * (scaleUp d ^ (d*(2*(T+1)+r)+L)) ≤ (2:ℚ)^(2*(T+1)) := by
    refine le_trans ?_ (power_total_bound hd f hf hv)
    exact h.elim (upper_power (scale_one d) (ntotal f) _) (lower_power (scale_one d) (ntotal f) _)
  rw [div_mul_div_comm,one_mul,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show (0:ℚ) < 2^(2*(T+1)) by positivity)).mp
  rw [one_mul]
  refine le_trans (le_of_eq (show _ = odds P * (2^(2*(T+1)+r) * scaleUp d ^ L) by
    rw [pow_add]; ring)) ?_
  rw [pow_add] at hh
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (powers_lower hd _) (by positivity)) (odds_nn _)

theorem bit_variance (f : α → ℕ) (hf : ∀ u, f u ≤ 1) :
    variance (fun u => (f u:ℚ)) ≤ avg (fun u => (f u:ℚ)) := by
  let g (u : α) := (f u:ℚ)
  have v : variance g = avg (fun a => g a ^2) - (avg g)^2 := by
    unfold variance
    simp only [sub_sq, mul_right_comm 2 _ (avg g), ave_add, ave_sub, ave_mul, ave_const]
    ring
  have e (u : α) : g u ^2 = g u := by
    unfold g
    rcases Nat.eq_zero_or_pos (f u) with h|h
    · simp [h]
    · simp [show f u = 1 from Nat.le_antisymm (hf u) h]
  change variance g ≤ avg g
  simp_rw [v,e]
  exact sub_le_self _ (sq_nonneg _)

end LatinGrid
