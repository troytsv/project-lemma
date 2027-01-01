import GCDefs

/-! Keep the original identifier and record a fresh bit at each split.
No finiteness or decidable equality on the type of identifiers is required. -/
namespace CriticalJoin.Greedy.Lift
open Finset
set_option autoImplicit false
universe u v

abbrev ID (ι : Type v) := ι × List Bool

variable {ι : Type v}

def start (i : ι) : ID ι := (i, [])

theorem start_inj : Function.Injective (start (ι := ι)) := by
  intro i j e
  exact congrArg Prod.fst e

def tag (b : Bool) (z : ID ι) : ID ι := (z.1, b :: z.2)

theorem tag_inj (b : Bool) : Function.Injective (tag (ι := ι) b) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  simpa [tag] using h

noncomputable def children (J : Finset (ID ι)) : Finset (ID ι) := by
  classical
  exact J.image (tag false) ∪ J.image (tag true)

theorem child_cases {J : Finset (ID ι)} {z : ID ι} (hz : z ∈ children J) :
    ∃ w ∈ J, z = tag false w ∨ z = tag true w := by
  classical
  unfold children at hz
  rcases mem_union.mp hz with h | h
  · obtain ⟨w, hw, e⟩ := mem_image.mp h
    exact ⟨w, hw, Or.inl e.symm⟩
  · obtain ⟨w, hw, e⟩ := mem_image.mp h
    exact ⟨w, hw, Or.inr e.symm⟩

theorem sum_children (J : Finset (ID ι)) (f : ID ι → ℝ) :
    ∑ z ∈ children J, f z = ∑ z ∈ J, (f (tag false z) + f (tag true z)) := by
  classical
  have dis : Disjoint (J.image (tag false)) (J.image (tag true)) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, h⟩ := mem_image.mp hz'
    simp [tag] at h
  unfold children
  rw [sum_union dis, sum_image (tag_inj false).injOn, sum_image (tag_inj true).injOn,
    sum_add_distrib]

/-- The branch to the right forgets exactly the chosen point. -/
def branch {δ : Type u} (l r : ID ι → δ) : ID ι → δ
  | (i, false :: s) => l (i, s)
  | (i, true :: s) => r (i, s)
  | (i, []) => l (i, [])

theorem branch_left {δ : Type u} (l r : ID ι → δ) (z : ID ι) :
    branch l r (tag false z) = l z := rfl

theorem branch_right {δ : Type u} (l r : ID ι → δ) (z : ID ι) :
    branch l r (tag true z) = r z := rfl

end CriticalJoin.Greedy.Lift
