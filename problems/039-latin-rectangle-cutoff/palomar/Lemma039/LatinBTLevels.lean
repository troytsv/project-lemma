module

public import Lemma039.LatinBTYoung
public import Lemma039.LatinBTWindow

@[expose] public section

open Finset LatinDisc
noncomputable section
namespace LatinBetween

variable {p : ℕ} [Fact p.Prime]

theorem cross_increment (A D B E : ZMod p → ℂ) :
    rms (cross A D) ≤ rms (cross B E) +
        (fullNorm (fun i => A i - B i) * (∑ i, ‖D i‖) +
         (∑ i, ‖B i‖) * fullNorm (fun i => D i - E i)) := by
  let X := cross (fun i => A i - B i) D
  let Y := cross B (fun i => D i - E i)
  have h : cross A D = fun q => cross B E q + (X q + Y q) := by
    funext q
    simp only [X,Y,cross,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [h]
  refine (rms_add (cross B E) (fun q => X q + Y q)).trans ?_
  exact add_le_add le_rfl ((rms_add X Y).trans (add_le_add (cross_left _ _) (cross_right _ _)))

def massPair (f g : ZMod p → ℂ) (k : ℕ) : ℝ := smooth f k + smooth g k

def levelNorm (f g : ZMod p → ℂ) (k : ℕ) : ℝ := rms (cross (spec f k) (spec g k))

theorem massPair_nonneg (f g : ZMod p → ℂ) (k : ℕ) : 0 ≤ massPair f g k := by
  unfold massPair smooth
  exact add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

theorem level_step (f g : ZMod p → ℂ) (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ s, ‖g s‖ ≤ 1)
    (tf : tv f ≤ 4) (tg : tv g ≤ 4) (k : ℕ) (hk : 0 < k) (hp : k ≤ p) :
    levelNorm f g k ≤ levelNorm f g (k+k) +
      2 * Real.sqrt ((k:ℝ)/p) * (massPair f g (k+k) + 5) := by
  let z := 2*Real.sqrt ((k:ℝ)/p)
  have hz : 0 ≤ z := by unfold z; positivity
  refine (cross_increment (spec f k) (spec g k) (spec f (k+k)) (spec g (k+k))).trans ?_
  refine add_le_add le_rfl ?_
  have h : smooth g k ≤ smooth g (k+k) + 5 := by
    linarith only [smooth_step g hg tg k hk hp]
  calc
    _ ≤ z * (smooth g (k+k) + 5) + smooth f (k+k) * z :=
       add_le_add (mul_le_mul (spec_diff f hf tf k hk) h
         (sum_nonneg fun _ _ => norm_nonneg _) hz)
        (mul_le_mul_of_nonneg_left (spec_diff g hg tg k hk)
          (sum_nonneg fun _ _ => norm_nonneg _))
    _ = _ := by unfold massPair z; ring

end LatinBetween
end
