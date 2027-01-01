import ELCopies

namespace CriticalJoin.Greedy.Lift
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]

noncomputable def row {δ : Type v} (I : Finset δ) (F : δ → Finset α)
    (x : δ → ℝ) (a : α) : ℝ :=
  ∑ i ∈ I, if a ∈ F i then x i else 0

variable (J : Finset (ID ι)) (G : ID ι → Finset α) (y : ID ι → ℝ) (a : α) (r : ℝ)

def sets : ID ι → Finset α := branch G (fun z => (G z).erase a)

/-- Retain a fraction r of each incident weight. Nonincident weights pass intact. -/
noncomputable def keep (z : ID ι) : ℝ := if a ∈ G z then r * y z else y z

noncomputable def weights : ID ι → ℝ :=
  branch (keep G y a r) (fun z => y z - keep G y a r z)

theorem pair (z : ID ι) :
    weights G y a r (tag false z) + weights G y a r (tag true z) = y z := by
  change keep G y a r z + (y z - keep G y a r z) = y z
  rw [add_comm, sub_add_cancel]

theorem nonneg (hy : ∀ z ∈ J, 0 ≤ y z) (lr : 0 ≤ r) (ur : r ≤ 1) :
    ∀ z ∈ children J, 0 ≤ weights G y a r z := by
  intro z hz
  obtain ⟨w, hw, e⟩ := child_cases hz
  have bounds : 0 ≤ keep G y a r w ∧ keep G y a r w ≤ y w := by
    unfold keep
    split
    · exact ⟨mul_nonneg lr (hy w hw), mul_le_of_le_one_left (hy w hw) ur⟩
    · exact ⟨hy w hw, le_rfl⟩
  rcases e with e | e
  · rw [e]; exact bounds.1
  · rw [e]; exact sub_nonneg.mpr bounds.2

/-- Every parent retains its own total, even when different parents have equal sets. -/
theorem preserve (f : ι → ℝ) :
    (∑ z ∈ children J, f z.1 * weights G y a r z) = ∑ z ∈ J, f z.1 * y z := by
  rw [sum_children]
  refine sum_congr rfl ?_
  intro z _
  change f z.1 * weights G y a r (tag false z) +
    f z.1 * weights G y a r (tag true z) = f z.1 * y z
  rw [← mul_add, pair]

theorem here :
    row (children J) (sets G a) (weights G y a r) a = r * row J G y a := by
  unfold row
  rw [sum_children, mul_sum]
  refine sum_congr rfl ?_
  intro z _
  by_cases h : a ∈ G z <;> simp [sets, weights, branch_left, branch_right, keep, h]

theorem elsewhere (b : α) (h : b ≠ a) :
    row (children J) (sets G a) (weights G y a r) b = row J G y b := by
  unfold row
  rw [sum_children]
  refine sum_congr rfl ?_
  intro z _
  by_cases h' : b ∈ G z
  · simpa [sets, branch_left, branch_right, h, h'] using pair G y a r z
  · simp [sets, branch_left, branch_right, h']

end CriticalJoin.Greedy.Lift
