import GCMain
import GCDefs

namespace CriticalJoin.Lines
open Finset RealPrice Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {T : Finset ι} {F : ι → Finset α} {W : Finset α}

/-- Disjointness is needed only for the traces on the original target. -/
theorem trace_count
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i ∩ W) (F j ∩ W)) :
    ((W \ T.biUnion F).card : ℝ) + (∑ i ∈ T, (orig F W i : ℝ)) = (W.card : ℝ) := by
  have eq : W ∩ T.biUnion F = T.biUnion (fun i => F i ∩ W) := by
    ext a
    constructor
    · intro h
      obtain ⟨hw, hin⟩ := mem_inter.mp h
      obtain ⟨i, hi, hit⟩ := mem_biUnion.mp hin
      exact mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hit, hw⟩⟩
    · intro h
      obtain ⟨i, hi, hit⟩ := mem_biUnion.mp h
      obtain ⟨ai, hw⟩ := mem_inter.mp hit
      exact mem_inter.mpr ⟨hw, mem_biUnion.mpr ⟨i, hi, ai⟩⟩
  have pair : (T : Set ι).PairwiseDisjoint (fun i => F i ∩ W) := by
    intro i hi j hj ne
    exact sep i hi j hj ne
  have card : (W \ T.biUnion F).card + ∑ i ∈ T, orig F W i = W.card := by
    have h := card_sdiff_add_card_inter W (T.biUnion F)
    rw [eq, card_biUnion pair] at h
    exact h
  exact_mod_cast card

theorem gain_total (A B : ℝ) (x : ι → ℝ) :
    (∑ i ∈ T, (A * x i + B * (orig F W i : ℝ) - 1)) =
      A * mass T x + B * (∑ i ∈ T, (orig F W i : ℝ)) - (T.card : ℝ) := by
  change _ = A * (∑ i ∈ T, x i) + _ - _
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
      nsmul_eq_mul, mul_one]

end CriticalJoin.Lines
