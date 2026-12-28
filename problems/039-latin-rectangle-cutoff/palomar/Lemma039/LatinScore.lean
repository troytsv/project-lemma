module

public import Lemma039.Keys

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {p : ℕ} [NeZero p]

private theorem fract_shift_injective (x : ℝ) :
    Function.Injective (fun s : ZMod p => Int.fract (arg s + x)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have recover (s : ZMod p) : Int.fract (Int.fract (arg s + x) - x) = arg s := by
    have h : Int.fract (arg s + x) - x + (⌊arg s + x⌋ : ℝ) = arg s := by
      linarith only [Int.fract_add_floor (arg s + x)]
    rw [← Int.fract_add_intCast (Int.fract (arg s + x) - x) ⌊arg s + x⌋, h]
    apply Int.fract_eq_self.mpr
    rw [arg, div_lt_iff₀ hp, one_mul]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, by exact_mod_cast ZMod.val_lt s⟩
  intro s r h
  have eq : arg s = arg r :=
    (recover s).symm.trans ((congrArg (fun u : ℝ => Int.fract (u - x)) h).trans (recover r))
  rw [arg, arg, div_left_inj₀ hp.ne', Nat.cast_inj] at eq
  exact ZMod.val_injective p eq

theorem fract_mass (x u : ℝ) :
    (∑ s : ZMod p, if Int.fract (arg s + x) = u then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ r : ZMod p, Int.fract (arg r + x) = u
  · obtain ⟨r, hr⟩ := h
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · simp [hr]
    · intro s _ hs
      exact ite_eq_right (fun he => hs (fract_shift_injective x (he.trans hr.symm)))
  · have miss (s : ZMod p) : Int.fract (arg s + x) ≠ u := fun he => h ⟨s, he⟩
    simp [miss]

theorem score_mass (x t : ℝ) :
    (∑ s ∈ LatinPhase.star p, if score x s = t then (1 : ℝ) else 0) ≤ 2 := by
  rw [sum_star]
  refine le_trans (sub_le_self _ ?_) ?_
  · split <;> norm_num
  calc
    _ ≤ ∑ s : ZMod p, ((if Int.fract (arg s + x) = t / 2 then (1 : ℝ) else 0) +
        (if Int.fract (arg s + x) = 1 - t / 2 then (1 : ℝ) else 0)) := by
      apply sum_le_sum
      intro s _
      by_cases h : score x s = t
      · rw [ite_eq_left h]
        rw [score, folded] at h
        rcases le_total (Int.fract (arg s + x)) (1 - Int.fract (arg s + x)) with hl | hr
        · rw [min_eq_left hl] at h
          rw [ite_eq_left (show Int.fract (arg s + x) = t / 2 by linarith only [h])]
          split <;> norm_num
        · rw [min_eq_right hr] at h
          rw [ite_eq_left (show Int.fract (arg s + x) = 1 - t / 2 by linarith only [h])]
          split <;> norm_num
      · rw [ite_eq_right h]
        apply add_nonneg <;> split <;> norm_num
    _ ≤ 2 := by
      rw [sum_add_distrib]
      linarith only [fract_mass (p := p) x (t / 2), fract_mass (p := p) x (1 - t / 2)]

end LatinCalibration
end
