module

public import Lemma039.PairBudget
public import Lemma039.Pricing

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E] {m p : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
  {μ : Law I} {z : E → H m} {g : I → E → ℝ → ℝ} {τ : E → E}
  {ρ u v : ℝ}

/-- The midpoint part of the normalized ordered-pair accounting, before
    interpreting random tie orders, row fluctuations, or column repairs. -/
def midBill (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (T : Finset (ZMod p)) : ℝ :=
  ((rows m T).card:ℝ)/2 *
    (∑ i ∈ symbols E T, ∑ j ∈ symbols E T, pairDeviation μ z g T i j) /
    ((symbols E T).card:ℝ)^2

omit [DecidableEq E] [Fact p.Prime] in
theorem pair_reorder (T : Finset (ZMod p)) (f : E × ZMod p → E × ZMod p → ℝ) :
    (∑ i ∈ symbols E T, ∑ j ∈ symbols E T, f i j) =
      ∑ a : E, ∑ c : E, ∑ x ∈ T, ∑ y ∈ T, f (a,x) (c,y) := by
  simp only [symbols, sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Estimates.all_pairs (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) :
    (∑ i ∈ symbols E T, ∑ j ∈ symbols E T, pairDeviation μ z g T i j) ≤
      ((symbols E T).card:ℝ)^2 * allowance p (symbols E T).card ρ u v +
      (T.card:ℝ)^2 * ((∑ a, ∑ c, mismatch τ z a c) / (3*width p)) +
      T.card * ((∑ a, ∑ c, collision z a c)/3) := by
  rw [pair_reorder]
  refine (sum_le_sum fun a _ => sum_le_sum fun c _ => h.pair_bill hp hT a c).trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, div_eq_mul_inv,
    ← sum_mul, ← mul_sum, symbol_count,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Estimates.direct [Nonempty E] (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) (hinj : Function.Injective z) :
    midBill μ z g T ≤ ((rows m T).card:ℝ)/2 * allowance p (symbols E T).card ρ u v := by
  have hn : 0 < ((symbols E T).card:ℝ) := by
    rw [symbol_count,Nat.cast_mul]
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hT.positive)
  have hzero (a c : E) : collision z a c = 0 := by simp [collision, delta, hinj.eq_iff]
  have H := h.all_pairs hp hT
  simp only [match_zero hinj h.phase,hzero,sum_const_zero,zero_div,mul_zero,add_zero] at H
  rw [midBill,div_le_iff₀ (sq_pos_of_pos hn),mul_assoc, mul_comm (allowance _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left H (by positivity)

theorem full_bill {γ : I → H m → ℝ → ℝ} (hp : 5 ≤ p) (hT : Transversal T)
    (h : Estimates p Neg.neg (id : H m → H m) μ γ ρ u v) :
    midBill μ id γ T ≤ ((rows m T).card:ℝ)/2 *
      allowance p (symbols (H m) T).card ρ u v :=
  h.direct hp hT Function.injective_id

theorem subset_bill {S : Finset (H m)} (hs : Stable Neg.neg S) (hS : S.Nonempty)
    {γ : I → ↥S → ℝ → ℝ} (hp : 5 ≤ p) (hT : Transversal T)
    (h : Estimates p (within hs) Subtype.val μ γ ρ u v) :
    midBill μ Subtype.val γ T ≤ ((rows m T).card:ℝ)/2 *
      allowance p (symbols (↥S) T).card ρ u v := by
  obtain ⟨a,ha⟩ := hS
  let : Nonempty ↥S := ⟨⟨a,ha⟩⟩
  exact h.direct hp hT Subtype.val_injective

/-- At equal bases, equal images have raw distance zero. Charging 1/3 plus
    the two approximation errors is sufficient. This improves the finite
    contribution from copying phases before any asymptotic argument. -/
theorem duplicate_bill {S : Finset (H m)} (hs : Stable Neg.neg S)
    {γ : I → Copies S → ℝ → ℝ} (hp : 5 ≤ p) (hT : Transversal T)
    (h : Estimates p (copyNeg hs) (forgetCopy S) μ γ ρ u v) :
    midBill μ (forgetCopy S) γ T ≤ ((rows m T).card:ℝ)/2 *
      allowance p (symbols (Copies S) T).card ρ u v +
      2 * (B m:ℝ) * S.card / (3*((m:ℝ)^2 + S.card)^2) := by
  have H := h.all_pairs hp hT
  rw [copy_defect_total hs,collision_total] at H
  rw [midBill]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity))
    (sq_nonneg _)).trans ?_
  rw [row_count,symbol_count,card_copies,← hT.real_card]
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hc : (0:ℝ) < (m:ℝ)^2 + S.card := by positivity
  have ht : (0:ℝ) < T.card := by exact_mod_cast hT.positive
  push_cast
  apply le_of_eq
  field_simp
  ring

end LatinPhase
end
