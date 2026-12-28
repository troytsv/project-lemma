module

public import Lemma039.Projection

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

theorem projection_bound {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    (τ : E → E) (i a : E) : |projection τ i a| ≤ 1 := by
  have hcard : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := E))
  have hone : (1 : ℝ) ≤ Fintype.card E := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := E)))
  have hlow : 0 ≤ 1 / (Fintype.card E : ℝ) := by positivity
  have hupp : 1 / (Fintype.card E : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hcard, one_mul]
    exact hone
  have hd (x : E) : 0 ≤ delta i x ∧ delta i x ≤ 1 := by
    unfold delta
    split <;> norm_num
  rw [projection, abs_le]
  constructor
  · linarith only [(hd a).1, (hd (τ a)).1, hupp]
  · linarith only [(hd a).2, (hd (τ a)).2, hlow]

/-- A signed projected coordinate detects every nonzero even, centered direction,
    even after a bounded perturbation of each probe. -/
theorem directions {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    {τ : E → E} (ht : Function.Involutive τ) (v : E → ℝ)
    (ev : ∀ i, v (τ i) = v i) (zero : ∑ i, v i = 0) (nz : ∃ i, v i ≠ 0)
    {C N : ℝ} (c0 : 0 ≤ C) (big : (Fintype.card E : ℝ) * C < N)
    (Y : E × Bool → E → ℝ)
    (close : ∀ i a, |Y i a - (if i.2 then N else -N) * projection τ i.1 a| ≤ C) :
    ∃ i, 0 < ∑ a, v a * Y i a := by
  obtain ⟨j, _, hmax⟩ := exists_max_image univ (fun i => |v i|) univ_nonempty
  obtain ⟨k, hk⟩ := nz
  have hpos : 0 < |v j| := (abs_pos.mpr hk).trans_le (hmax k (mem_univ k))
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then N else -N) * v j = N * |v j| := by
    rcases le_total 0 (v j) with hj | hj
    · exact ⟨true, by simp [abs_of_nonneg hj]⟩
    · exact ⟨false, by simp [abs_of_nonpos hj]⟩
  let t : ℝ := if b then N else -N
  have hmain : (∑ a, v a * (t * projection τ j a)) = N * |v j| := by
    calc
      _ = t * ∑ a, projection τ j a * v a := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [projection_fixed ht v ev zero]; exact hb
  have herror : (∑ a, (v a * (t * projection τ j a) - v a * Y (j, b) a)) ≤
      ∑ _ : E, |v j| * C := by
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (close (j, b) a) (abs_nonneg (v a))).trans
      (mul_le_mul_of_nonneg_right (hmax a (mem_univ a)) c0)
  rw [sum_sub_distrib, hmain, sum_const, card_univ, nsmul_eq_mul] at herror
  refine ⟨(j, b), ?_⟩
  linarith only [herror, mul_lt_mul_of_pos_right big hpos]

end LatinCalibration
end
