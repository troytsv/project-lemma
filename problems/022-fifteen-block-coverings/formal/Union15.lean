import Physical15

open Finset
namespace Stars15.Model

variable (z : Model)

private theorem count_covered (cov : ∀ x, (star z.G x).Nonempty) (u : Edge) :
    u.card ≤ ∑ q ∈ z.G, (u ∩ q).card := by
  have one (x : Site) (_ : x ∈ u) : 1 ≤ ∑ q ∈ z.G, if x ∈ q then (1 : ℕ) else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact card_pos.mpr (cov x)
  have count := sum_le_sum one
  rw [sum_const, smul_eq_mul, mul_one, sum_comm] at count
  refine count.trans_eq ?_
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]

/-- After fixing a high edge, each remaining one contributes at most its
size minus one to coverage outside the fixed edge. -/
theorem union_size (cov : ∀ x, (star z.G x).Nonempty) :
    15 + z.G.card ≤ 1 + ∑ q ∈ z.G, q.card := by
  obtain ⟨q,hq⟩ := cov 0
  have hqG := (mem_filter.mp hq).1
  let u : Edge := univ \ q
  have size : u.card + q.card = 15 := by
    simpa [u,Site] using card_sdiff_add_card_eq_card (subset_univ q)
  have count := z.count_covered cov u
  have disj : u ∩ q = ∅ := by ext x; simp [u]
  rw [← sum_erase_add z.G (fun p => (u ∩ p).card) hqG, disj, card_empty, add_zero] at count
  have step (p : Edge) (hp : p ∈ z.G.erase q) : (u ∩ p).card + 1 ≤ p.card := by
    have hpG := (mem_erase.mp hp).2
    have hit := card_pos.mpr (z.hi p (mem_filter.mp hpG).1 q (mem_filter.mp hqG).1)
    rw [show u ∩ p = p \ q by ext x; simp [u,and_comm]]
    have eq := card_sdiff_add_card_inter p q
    omega
  have bound := sum_le_sum step
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hqG] at bound
  rw [← sum_erase_add z.G (fun p => p.card) hqG]
  omega

/-- Covering all four sites with three high edges costs at least one
extra meeting per four, charged at the minimum high weight. -/
theorem three_cost (t : z.F.card = 12) (h : z.G.card = 3)
    (cov : ∀ x, (star z.G x).Nonempty)
    (lower : ∀ q ∈ z.G, (3:ℝ)/2 ≤ z.w q) : 6 ≤ z.D z.F := by
  have charge (p : Edge) (hp : p ∈ z.F) :
      (3 : ℝ)/2 ≤ ∑ q ∈ z.G, (extra p q : ℝ) * z.w q := by
    have hp4 : p.card = 4 := (mem_filter.mp hp).2
    have hits := z.count_covered cov p
    have step (q : Edge) (hq : q ∈ z.G) : (p ∩ q).card ≤ extra p q + 1 := by
      have hq5 : 4 < q.card := (mem_filter.mp hq).2
      have hne : p ≠ q := by intro eq; subst q; omega
      rw [extra, ite_eq_right hne]
      omega
    have total := sum_le_sum step
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h] at total
    have one : (1 : ℝ) ≤ ((∑ q ∈ z.G, extra p q) : ℕ) := by
      exact_mod_cast (show 1 ≤ ∑ q ∈ z.G, extra p q by omega)
    calc
      _ ≤ ((∑ q ∈ z.G, extra p q : ℕ) : ℝ) * (3/2) :=
        le_mul_of_one_le_left (by norm_num) one
      _ ≤ _ := by
        rw [Nat.cast_sum, sum_mul]
        exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (lower q hq) (Nat.cast_nonneg _)
  have total := sum_le_sum charge
  rw [sum_const, nsmul_eq_mul, t] at total
  change (12 : ℕ) * ((3 : ℝ)/2) ≤ z.highCost z.F at total
  norm_num at total
  have nonneg : 0 ≤ z.repeatCost z.F := sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)
  linarith only [total, nonneg, z.pay z.F Subset.rfl]

end Stars15.Model
