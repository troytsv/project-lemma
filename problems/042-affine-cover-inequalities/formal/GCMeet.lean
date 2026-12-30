import GCLoads

namespace CriticalJoin.Greedy

open Finset RealPrice

universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

/-- Each blocked ID spends its mass at least once on the chosen column.
At each of its original points the chosen ID already spends its own mass. -/
theorem meet_mass {i : ι} {J : Finset ι}
    (hx : ExactLoad I F W x) (hp : ∀ j ∈ I, 0 ≤ x j) (hi : i ∈ I)
    (sub : J ⊆ I) (miss : i ∉ J)
    (meet : ∀ j ∈ J, ∃ a ∈ F i ∩ W, a ∈ F j) :
    (∑ j ∈ J, x j) ≤ (orig F W i : ℝ) * (1 - x i) := by
  classical
  let M : α → ι → ℝ := fun a j => if a ∈ F j then x j else 0
  have nn (a : α) (j : ι) (hj : j ∈ I) : 0 ≤ M a j := by
    dsimp [M]
    split
    · exact hp j hj
    · exact le_rfl
  have incl : insert i J ⊆ I := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj'
    · exact hi
    · exact sub hj'
  calc
    (∑ j ∈ J, x j) ≤ ∑ j ∈ J, ∑ a ∈ F i ∩ W, M a j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨a, ha, haj⟩ := meet j hj
      calc
        x j = M a j := by simp [M, haj]
        _ ≤ ∑ b ∈ F i ∩ W, M b j :=
          single_le_sum (f := fun b => M b j) (fun b _ => nn b j (sub hj)) ha
    _ = ∑ a ∈ F i ∩ W, ∑ j ∈ J, M a j := sum_comm
    _ ≤ ∑ _a ∈ F i ∩ W, (1 - x i) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hai, haW⟩ := mem_inter.mp ha
      have full : (∑ j ∈ I, M a j) = 1 := hx a haW
      have own : M a i = x i := by simp [M, hai]
      have h : (∑ j ∈ insert i J, M a j) ≤ ∑ j ∈ I, M a j :=
        sum_le_sum_of_subset_of_nonneg incl (fun j hj _ => nn a j hj)
      rw [sum_insert miss, own, full] at h
      rw [le_sub_iff_add_le, add_comm]
      exact h
    _ = _ := by
      change _ = ((F i ∩ W).card : ℝ) * (1 - x i)
      simp only [sum_const, nsmul_eq_mul]

end CriticalJoin.Greedy
