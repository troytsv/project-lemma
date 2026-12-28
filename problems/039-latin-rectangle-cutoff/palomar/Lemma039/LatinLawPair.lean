module

public import Lemma039.LatinLawRegular
public import Lemma039.LatinLawSame
public import Lemma039.LatinLawAliases

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinLaw

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E] {m p : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x : ZMod p}
  {μ : Law I} {z : E → H m} {g : I → E → ℝ → ℝ} {τ : E → E}
  {ρ u v : ℝ}

/-- The omitted base index is charged separately. Its absence from the
    regular term matters even though it disappears in the limiting price. -/
theorem pair_error (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) (a c : E) :
    |(∑ x ∈ T, ∑ y ∈ T, pairDeviation μ z g T (a,x) (c,y)) -
      ((T.card:ℝ)*(T.card-1) * (mismatch τ z a c / (3*width p)) +
        T.card * (collision z a c/3))| ≤
      (T.card:ℝ)^2 * allowance p (symbols E T).card ρ u v := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  let base := ((T.card:ℝ)-1)*(mismatch τ z a c / (3*width p)) + collision z a c/3
  have mass : (T.card:ℝ)*(T.card-1) * (mismatch τ z a c / (3*width p)) +
        T.card * (collision z a c/3) = ∑ _ ∈ T, base := by
    rw [sum_const,nsmul_eq_mul]
    unfold base
    ring
  have hmain (x) (hx : x ∈ T) :
      |(∑ y ∈ T, pairDeviation μ z g T (a,x) (c,y)) - base| ≤
      T.card*ordinaryCost p u v + sameCost p (symbols E T).card ρ := by
    unfold base
    rw [← sum_erase_add _ _ hx,add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add ((regular_error h hp hT hx a c).trans ?_)
      (same_error h hp hT hx a c))
    have hu := h.cal_nonneg
    have hv := h.var_nonneg
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by unfold ordinaryCost; positivity)
  rw [mass, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hmain).trans ?_)
  rw [sum_const,nsmul_eq_mul,allowance]
  have ht : (T.card:ℝ) * (2 / width p) = 1 := by
    rw [← mul_div_assoc,mul_comm (T.card:ℝ),hT.real_card,div_self hw.ne']
  have ht' := congrArg (fun r : ℝ => T.card * r * sameCost p (symbols E T).card ρ) ht
  exact le_of_eq (by linarith only [ht'])

end LatinLaw
end
