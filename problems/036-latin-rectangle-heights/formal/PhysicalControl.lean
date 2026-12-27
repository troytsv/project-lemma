import AngleControl
import Stress

open Real LatinRectangle
noncomputable section
namespace LatinFloor

/-- Rows 0123 and 1032 are both self-inverse. -/
def swapped (i : Fin 2) (j : Fin 4) : Fin 4 :=
  if i.val = 0 then j else if j.val % 2 = 0 then j+1 else j-1

theorem swap_check :
    (∀ i j, swapped i (swapped i j) = j) ∧
    (∀ j i r, swapped i j = swapped r j → i = r) := by decide

def swappedRows : Rectangle 2 4 where
  pos i := ⟨swapped i,swapped i,swap_check.1 i,swap_check.1 i⟩
  distinctColumns j := fun _ _ h => swap_check.2 j _ _ h

def splitSign (x : Fin 4) : ℝ := if x.val < 2 then 1 else -1

theorem swap_score : imbalance swappedRows = 16/3 := by
  have h : LatinGrid.threeN swappedRows.pos = 16 := by decide
  have hh := LatinGrid.three_cast swappedRows.pos
  rw [h] at hh
  change LatinGrid.raw swappedRows.pos = 16/3
  norm_num at hh
  linarith

theorem sign_check :
    (∑ x, splitSign x) = 0 ∧ (∀ x, |splitSign x| ≤ 1) ∧
    (∑ x, (splitSign x)^2) = 4 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Fin.sum_univ_succ,splitSign]
  · intro x
    unfold splitSign
    split <;> norm_num
  · norm_num [Fin.sum_univ_succ,splitSign]

theorem swap_energy (i : Fin 2) : energy splitSign (swappedRows.pos i) = 12 := by
  have hl (x : Fin 4) : splitSign x = splitSign ((swappedRows.pos i) x) := by
    unfold splitSign
    have h : ∀ i j, j.val < 2 ↔ (swappedRows.pos i j).val < 2 := by decide
    exact if_congr (h i x) rfl rfl
  let f (j : ℕ) : ℝ := if j < 2 then 1 else -1
  have hp (j : ℕ) (hj : j < 4) :
      (∑ x, if ((swappedRows.pos i) x).val < j then splitSign x else 0) =
      ∑ t ∈ Finset.range j, f t := by
    conv_lhs => enter [2,x,2]; rw [hl x]
    exact prefix_reindex f (swappedRows.pos i) j hj.le
  rw [energy_eq_cut_sum _ _ sign_check.1]
  have he := Finset.sum_congr (s₁ := Finset.range 4) rfl
    (fun j hj => congrArg (fun t : ℝ => t^2) (hp j (Finset.mem_range.mp hj)))
  rw [he]
  norm_num [Finset.sum_range_succ,f]

/-- The factor of two is attained for a nonzero score.
With a single copy of the unordered imbalance the bound is false. -/
theorem factor_two :
    (∑ i, energy splitSign (swappedRows.pos i)) -
        (2:ℝ)*(4+1)/3 * (∑ x, (splitSign x)^2) =
      2 * (imbalance swappedRows:ℝ) ∧
    (imbalance swappedRows:ℝ) < 2 * (imbalance swappedRows:ℝ) := by
  simp_rw [swap_energy,sign_check.2.2,swap_score]
  norm_num

def singleton : Rectangle 1 2 where
  pos _ := Equiv.refl _
  distinctColumns _ := fun _ _ _ => Subsingleton.elim _ _

/-- The additive correction in (1a) cannot be discarded at all widths. -/
theorem correction_needed :
    imbalance singleton = 0 ∧
      (imbalance singleton:ℝ) < (2:ℝ)^3/12 * (6/π^2-1/2) := by
  have h : LatinGrid.threeN singleton.pos = 0 := by decide
  have hh := LatinGrid.three_cast singleton.pos
  rw [h] at hh
  have hz : imbalance singleton = 0 := by
    change LatinGrid.raw singleton.pos = 0
    norm_num at hh
    linarith
  rw [hz]
  norm_num
  linarith only [cutoff_control.1]

end LatinFloor
end
