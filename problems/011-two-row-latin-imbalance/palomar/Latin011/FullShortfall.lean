module

public import Latin011.ShortfallRank
public import Latin011.ShortfallPSD

@[expose] public section

open LatinRectangle
namespace LatinFullKernel

theorem rank_product (q : ℕ) (hq : 0 < q) (k l : Fin 10)
    (x y : Fin (48*q) → Fin (48*q)) :
    0 ≤ ∑ i, ∑ j, corrAt k q (rankGap (x i).val (x j).val) *
      corrAt l q (rankGap (y i).val (y j).val) :=
  corrAt_product_nonneg hq k l x y

/-- Finite physical bound on the cofinal sequence of orders 48q. -/
theorem full_shortfall_bound (q : ℕ) (hq : 0 < q) (L : Rectangle 2 (48*q)) :
    (1047949:ℚ)/9600000 ≤ imbalance L/((48*q:ℕ):ℚ)^3 +
      2*(((48*q:ℕ):ℚ)+1)/(3*((48*q:ℕ):ℚ)^2) :=
  finite_of_certificate Data.meshBounds q hq L (rank_product q hq)

theorem full_shortfall_eventual (ε : ℚ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ L : Rectangle 2 (48*q),
      (1047949:ℚ)/9600000 - ε ≤ imbalance L/((48*q:ℕ):ℚ)^3 := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (2/ε)
  refine ⟨Q+1, ?_⟩
  intro q hq L
  have hqpos : 0 < q := by omega
  have npos : (0:ℚ) < ((48*q:ℕ):ℚ) := by positivity
  have hn : (1:ℚ) ≤ ((48*q:ℕ):ℚ) := by exact_mod_cast (show 1 ≤ 48*q by omega)
  have hQn : (Q:ℚ) ≤ ((48*q:ℕ):ℚ) := by exact_mod_cast (show Q ≤ 48*q by omega)
  have he := (div_lt_iff₀ hε).mp (hQ.trans_le hQn)
  have hm := mul_le_mul_of_nonneg_right he.le npos.le
  have err : 2*(((48*q:ℕ):ℚ)+1)/(3*((48*q:ℕ):ℚ)^2) ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < 3*((48*q:ℕ):ℚ)^2)).mpr
    nlinarith only [hm, hn, he, hε, sq_nonneg (((48*q:ℕ):ℚ)-1)]
  linarith [full_shortfall_bound q hqpos L]

end LatinFullKernel
