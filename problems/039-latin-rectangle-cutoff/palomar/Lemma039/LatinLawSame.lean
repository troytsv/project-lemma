module

public import Lemma039.PairBudget

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinLaw

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E] {m p : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x : ZMod p}
  {μ : Law I} {z : E → H m} {g : I → E → ℝ → ℝ} {τ : E → E}
  {ρ u v : ℝ}

/-- The same-coordinate deviation detects precisely the ordered collisions
    of distinct classes, up to the finite same-coordinate error. -/
theorem same_error (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T) (a c : E) :
    |pairDeviation μ z g T (a,x) (c,x) - collision z a c/3| ≤
      sameCost p (symbols E T).card ρ := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  refine abs_le.mpr ⟨?_, sub_le_iff_le_add.mpr (h.same_bill hp hT hx a c)⟩
  rw [collision_bit]
  by_cases hal : a ≠ c ∧ z a = z c
  · have hn : 0 < (symbols E T).card :=
      card_pos.mpr ⟨(a,x), mem_product.mpr ⟨mem_univ _, hx⟩⟩
    have hzero : rawLine (1 : ZMod p) (z a) (z c) = 0 := by
      rw [hal.2]
      simp [rawLine,rowMean,lineMean,lineSum,raw]
    have hc := observation_close μ hT hx h.compatible h.close a c
    rw [hzero, sub_zero] at hc
    have ht := le_abs_self ((1:ℝ)/3 - target (symbols E T).card)
    rw [target_error _ hn] at ht
    have hδ := neg_le_abs (observation μ z g T (a,x) (c,x) - target (symbols E T).card)
    have hne : (a,x) ≠ (c,x) := fun he => hal.1 (congrArg Prod.fst he)
    rw [ite_eq_left hal, pairDeviation, ite_eq_right hne, sameCost]
    linarith only [hδ, ht, (abs_le.mp hc).2, show 0 ≤ 2 / width p by positivity]
  · rw [ite_eq_right hal, zero_div, sub_zero]
    have hρ := h.radius
    have hs : 0 ≤ sameCost p (symbols E T).card ρ := by
      unfold sameCost
      positivity
    refine (neg_nonpos.mpr hs).trans ?_
    unfold pairDeviation
    split
    · exact le_rfl
    · exact abs_nonneg _

end LatinLaw
end
