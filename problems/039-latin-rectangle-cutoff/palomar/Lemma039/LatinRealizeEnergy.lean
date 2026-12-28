module

public import Lemma039.LatinRealizeChoice

@[expose] public section

open Finset LatinPhase

namespace LatinRealize

/-- The same supported draw in each row works for every coordinate.
    Squaring the total loss avoids any division by the number of coordinates. -/
theorem choose_l1 {I P : Type*} [Fintype I] {k : ℕ}
    (μ : Law I) (S : Finset P) (v : Fin k → I → P → ℝ) {D : ℝ}
    (hD : 0 ≤ D)
    (hz : ∀ r x, ∑ i, μ.w i * v r i x = 0)
    (hb : ∀ r x, ∑ i, μ.w i * (v r i x)^2 ≤ (2*D)^2) :
    ∃ a : Fin k → I, (∀ r, 0 < μ.w (a r)) ∧
      (∑ x ∈ S, |∑ r, v r (a r) x|) ≤ 2*D*Real.sqrt k*S.card := by
  obtain ⟨a, ha, he⟩ := choose_energy μ (univ : Finset (Fin k)) S v hz hb
  rw [card_univ, Fintype.card_fin] at he
  refine ⟨a, ha, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => |∑ r, v r (a r) x|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at cs
  refine (cs.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_
  rw [mul_pow (2*D*Real.sqrt k), mul_pow (2*D) (Real.sqrt k), Real.sq_sqrt (by positivity)]
  ring

end LatinRealize
