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

/-- Compare to the alias term itself, counting only genuinely unequal base indices. -/
theorem regular_error (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T) (a c : E) :
    |(∑ y ∈ T.erase x, pairDeviation μ z g T (a,x) (c,y)) -
       ((T.card:ℝ)-1) * (mismatch τ z a c / (3*width p))| ≤
      ((T.card:ℝ)-1) * ordinaryCost p u v := by
  let R := target (symbols E T).card
  let δ := mismatch τ z a c / (3*width p)
  let f := fun y => observation μ z g T (a,x) (c,y)
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have hδ : 0 ≤ δ := by
    apply div_nonneg _ (by positivity)
    rcases defect_three h.phase a c with ht|ht|ht <;> rw [ht] <;> norm_num
  have hs : ∑ y ∈ T.erase x, |f y - (R+δ)| ≤
      (T.erase x).card * ordinaryCost p u v := by
    refine (observation_sum μ hp hT hx h.compatible a c (h.changed a c)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left (h.calibrated a c) _) _) (Nat.cast_nonneg _)
  have e : ((T.erase x).card:ℝ) = (T.card:ℝ)-1 := by
    rw [card_erase_of_mem hx,Nat.cast_sub hT.positive,Nat.cast_one]
  have mass : ((T.card:ℝ)-1)*δ = ∑ _ ∈ T.erase x, δ := by
    rw [sum_const,nsmul_eq_mul,e]
  rw [mass, ← sum_sub_distrib, ← e]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) hs)
  intro y hy
  have ne : (a,x) ≠ (c,y) := fun hh => (mem_erase.mp hy).1 (congrArg Prod.snd hh.symm)
  rw [pairDeviation,ite_eq_right ne]
  have step := abs_abs_sub_abs_le (f y - R) δ
  rw [abs_of_nonneg hδ, ← sub_add_eq_sub_sub] at step
  exact step

end LatinLaw
end
