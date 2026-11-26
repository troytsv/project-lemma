import BranchPrice

namespace CoverForty.GradedPrice
open Finset Incidence PriceCertificate BranchPrice

/-- Each coordinate has capacity twelve, and each low anchor can charge
at most eight excess units to the entire physical population. -/
theorem all_point_price_bound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {d : ℕ} (anchor : Fin d → Point)
    (anchorLow : ∀ j, rank B (anchor j) = 4) (cp : Block → ℕ) (ep : Fin d → ℕ) :
    (∑ x : Point, priceCost (fun j => row B (anchor j)) cp ep (row B x)) ≤
      (∑ i, cp i * 12) + ∑ j, ep j * 8 := by
  have co (i : Block) : (∑ x : Point, coordUse (row B x) i) ≤ 12 := by
    have count : (∑ x : Point, coordUse (row B x) i) = (B i).card := by
      simp [coordUse,row,sum_ite_mem]
    rw [count]
    exact cap i
  have ex (j : Fin d) : (∑ x : Point, extraUse (row B x) (row B (anchor j))) ≤ 8 := by
    have same (x : Point) : extraUse (row B x) (row B (anchor j)) = excess B (anchor j) x := by
      simp [extraUse,excess,hits,inter_comm]
    simp_rw [same]
    have diag : excess B (anchor j) (anchor j) = 3 := by
      have r : (row B (anchor j)).card = 4 := anchorLow j
      simp [excess,hits,r]
    rw [← sum_erase_add (s := univ) (f := excess B (anchor j)) (mem_univ (anchor j)),diag]
    have b := row_budget cap cov (anchor j)
    rw [anchorLow] at b
    omega
  unfold priceCost
  rw [sum_add_distrib,sum_comm (f := fun x i => cp i * coordUse (row B x) i),
    sum_comm (f := fun x j => ep j * extraUse (row B x) (row B (anchor j)))]
  simp only [← mul_sum]
  exact add_le_add (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (co i))
    (sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ex j))

/-- A protected-row intersection produces an initial-pool representative
contained in the given row. -/
theorem initial_dominates {d : ℕ} (core : Fin d → ℕ) {R : Finset Block}
    (meet : ∀ j, (R ∩ maskRow (core j)).Nonempty) :
    Dominates (initialPool core) R := by
  have traverse (cuts : List ℕ) (pool : List ℕ) (start : Dominates pool R)
      (hit : ∀ m ∈ cuts, (R ∩ maskRow m).Nonempty) :
      Dominates (cuts.foldl refinePool pool) R := by
    induction cuts generalizing pool with
    | nil => exact start
    | cons m ms ih =>
      exact ih _ (refine_dominates start (hit m List.mem_cons_self))
        (fun q hq => hit q (List.mem_cons_of_mem _ hq))
  apply traverse _ _ ⟨0,by simp,by simp⟩
  intro m hm
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
  rw [← hj]
  exact meet j

end CoverForty.GradedPrice
