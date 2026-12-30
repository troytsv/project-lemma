import GCDefs

/-! Local accounting for the sorted choice. The active list may have lost
positive mass, even on labels disjoint from all earlier choices. -/
namespace CriticalJoin.Lines
open Finset RealPrice Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I J N : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

theorem cap_subset
    (pos : ∀ i ∈ I, 0 < x i)
    (cap : ∀ a ∈ W, (∑ i ∈ I, if a ∈ F i then x i else 0) ≤ 1) (sub : J ⊆ I) :
    ∀ a ∈ W, (∑ i ∈ J, if a ∈ F i then x i else 0) ≤ 1 := by
  intro a ha
  refine le_trans ?_ (cap a ha)
  apply sum_le_sum_of_subset_of_nonneg sub
  intro i hi _
  split
  · exact (pos i hi).le
  · exact le_rfl

/-- Adapt the incidence count of Greedy.meet_mass to a load cap. N contains
the chosen ID exactly once, including when its trace is empty. -/
theorem blocked_mass {i : ι}
    (pos : ∀ j ∈ I, 0 < x j)
    (cap : ∀ a ∈ W, (∑ j ∈ I, if a ∈ F j then x j else 0) ≤ 1)
    (sub : N ⊆ I) (hi : i ∈ N)
    (hit : ∀ j ∈ N, j ≠ i → ∃ a ∈ F i ∩ W, a ∈ F j) :
    x i ≤ mass N x ∧
    mass N x ≤ (orig F W i : ℝ) - ((orig F W i : ℝ) - 1) * x i := by
  classical
  let f : α → ι → ℝ := fun a j => if a ∈ F j then x j else 0
  have nn (a : α) (j : ι) (h : j ∈ N) : 0 ≤ f a j := by
    dsimp [f]
    split
    · exact (pos j (sub h)).le
    · exact le_rfl
  have others : (∑ j ∈ N.erase i, x j) ≤ (orig F W i : ℝ) * (1 - x i) := by
    calc
      _ ≤ ∑ j ∈ N.erase i, ∑ a ∈ F i ∩ W, f a j := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨ne, h⟩ := mem_erase.mp hj
        obtain ⟨a, ha, aj⟩ := hit j h ne
        calc
          x j = f a j := by simp [f, aj]
          _ ≤ ∑ z ∈ F i ∩ W, f z j :=
            single_le_sum (f := fun z => f z j) (fun z _ => nn z j h) ha
      _ = ∑ a ∈ F i ∩ W, ∑ j ∈ N.erase i, f a j := sum_comm
      _ ≤ ∑ _a ∈ F i ∩ W, (1 - x i) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨ai, aw⟩ := mem_inter.mp ha
        have bound : (∑ j ∈ N, f a j) ≤ 1 := cap_subset pos cap sub a aw
        have own : f a i = x i := by simp [f, ai]
        rw [← sum_erase_add N (f a) hi, own] at bound
        exact le_sub_iff_add_le.mpr bound
      _ = _ := by
        change _ = ((F i ∩ W).card : ℝ) * (1 - x i)
        simp only [sum_const, nsmul_eq_mul]
  have cut : (∑ j ∈ N.erase i, x j) + x i = mass N x := sum_erase_add N x hi
  refine ⟨single_le_sum (f := x) (fun j hj => (pos j (sub hj)).le) hi, ?_⟩
  linarith only [others, cut]

end CriticalJoin.Lines
