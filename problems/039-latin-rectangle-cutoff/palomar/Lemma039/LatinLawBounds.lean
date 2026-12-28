module

public import Lemma039.LatinLawPair

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinLaw

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E] {m p : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x : ZMod p}
  {μ : Law I} {z : E → H m} {g : I → E → ℝ → ℝ} {τ : E → E}
  {ρ u v : ℝ}

/-- Alias mass counts ordered pairs, excluding the actual diagonal. -/
def aliasPrice (z : E → H m) : ℝ :=
  (B m : ℝ) * (∑ a, ∑ c, collision z a c) / (3 * (Fintype.card E : ℝ)^2)

omit [NeZero m] in
theorem alias_nonneg (z : E → H m) : 0 ≤ aliasPrice z := by
  rw [aliasPrice,alias_count]
  positivity

omit [NeZero m] in
theorem alias_le [Nonempty E] (z : E → H m) : aliasPrice z ≤ B m / (3:ℝ) := by
  have hc : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hU : (∑ a, ∑ c, collision z a c) ≤ (Fintype.card E : ℝ)^2 := by
    rw [alias_count]
    have h := card_filter_le ((univ : Finset E) ×ˢ (univ : Finset E))
      (fun ac : E × E => ac.1 ≠ ac.2 ∧ z ac.1 = z ac.2)
    rw [card_product, card_univ,← sq] at h
    exact_mod_cast h
  rw [aliasPrice, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem population_error (h : Estimates p τ z μ g ρ u v)
    (ht : Function.Involutive τ) (hp : 5 ≤ p) (hT : Transversal T) :
    |(∑ i ∈ symbols E T, ∑ j ∈ symbols E T, pairDeviation μ z g T i j) -
      ((T.card:ℝ)*(T.card-1) * (2*(∑ a, ∑ c, collision z a c) / (3*width p)) +
        T.card * ((∑ a, ∑ c, collision z a c)/3))| ≤
      ((symbols E T).card:ℝ)^2 * allowance p (symbols E T).card ρ u v := by
  let f (a c : E) := (T.card:ℝ)*(T.card-1) * (mismatch τ z a c / (3*width p)) +
        T.card * (collision z a c/3)
  have eq : (∑ a, ∑ c, f a c) =
      (T.card:ℝ)*(T.card-1) * (2*(∑ a, ∑ c, collision z a c) / (3*width p)) +
        T.card * ((∑ a, ∑ c, collision z a c)/3) := by
    unfold f
    simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum, defect_total ht h.phase]
  rw [pair_reorder,← eq,← sum_sub_distrib]
  have per (a : E) (_ : a ∈ univ) :
      |(∑ c, ((∑ x ∈ T, ∑ y ∈ T, pairDeviation μ z g T (a,x) (c,y)) - f a c))| ≤
      ∑ _ : E, (T.card:ℝ)^2 * allowance p (symbols E T).card ρ u v := by
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => pair_error h hp hT a c)
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum per).trans ?_)
  simp only [sum_const,nsmul_eq_mul,card_univ,symbol_count,Nat.cast_mul]
  exact le_of_eq (by ring)

/-- Finite two-sided formula. Losing one regular partner changes the
    limiting charge by exactly the factor 1−1/d in the center. -/
theorem centered [Nonempty E] (h : Estimates p τ z μ g ρ u v)
    (ht : Function.Involutive τ) (hp : 5 ≤ p) (hT : Transversal T) :
    |midBill μ z g T - aliasPrice z * (1-1/width p)| ≤
      ((rows m T).card:ℝ)/2 * allowance p (symbols E T).card ρ u v := by
  have hc : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht' : 0 < (T.card:ℝ) := by exact_mod_cast hT.positive
  have hn : 0 < ((symbols E T).card:ℝ) := by
    rw [symbol_count,Nat.cast_mul]
    exact mul_pos hc ht'
  have cent : aliasPrice z * (1-1/width p) =
      ((rows m T).card:ℝ)/2 *
      ((T.card:ℝ)*(T.card-1) * (2*(∑ a, ∑ c, collision z a c) / (3*width p)) +
        T.card * ((∑ a, ∑ c, collision z a c)/3)) / ((symbols E T).card:ℝ)^2 := by
    rw [aliasPrice, row_count, symbol_count, ← hT.real_card]
    push_cast
    field_simp
    ring
  rw [midBill,cent,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ (rows m T).card/2 by positivity),abs_of_nonneg (sq_nonneg ((symbols E T).card:ℝ))]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (population_error h ht hp hT) (by positivity))
      (sq_nonneg _)).trans ?_
  apply le_of_eq
  field_simp

end LatinLaw
end
