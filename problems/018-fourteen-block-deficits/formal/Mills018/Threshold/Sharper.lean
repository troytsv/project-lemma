module
public import Mills018.Threshold.Tests

@[expose] public section
open Finset
namespace Mills018.Threshold

/-- Test capacities surviving the strengthened physical density bound and replication. -/
def reducedTests : Finset ℕ :=
  maximalTests.filter fun t => 2*t < 51*(23*t%7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem reduced_test_list : reducedTests =
    {15,19,23,27,36,40,44,48,61,65,69,86,90,111} := by decide

theorem reduced_test_count : reducedTests.card = 14 := by
  rw [reduced_test_list]
  decide

theorem stronger_failure {k v : ℕ} (hk : 6 ≤ k) (cover : Admits k v) (bad : target k < v) :
    v = 23*k/7 ∧ k%21 ∈ exceptional ∧ 2*k < 51*(23*k%7) := by
  obtain ⟨eq,he,_⟩ := failure_conditions hk cover bad
  have hv : 2 ≤ v := by omega
  have far : 357*v < 1171*k := lt_of_not_ge (fun hr => (not_le.mpr bad) (stronger_near_upper hv cover hr))
  refine ⟨eq,he,?_⟩
  omega

/-- Exact physical equivalence at every proposed threshold starting from seven. -/
theorem reduced_above {K : ℕ} (hK : 7 ≤ K) :
    (∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)) ↔
      ∀ t ∈ reducedTests, K ≤ t → ¬ Admits t (23*t/7) := by
  rw [tests_above hK]
  constructor
  · intro tests t ht
    exact tests t (mem_filter.mp ht).1
  · intro tests t ht hKt cover
    have bad := test_exceeds_target ht
    obtain ⟨_,_,hr⟩ := stronger_failure (by omega) cover bad
    exact tests t (mem_filter.mpr ⟨ht,hr⟩) hKt cover

/-- The stated residue formula holds unconditionally from capacity 112. -/
theorem maximum_112 {k : ℕ} (hk : 112 ≤ k) :
    IsGreatest {v : ℕ | Admits k v} (target k) := by
  apply (reduced_above (K := 112) (by decide)).mpr _ k hk
  intro t ht h112
  rw [reduced_test_list] at ht
  simp only [mem_insert,mem_singleton] at ht
  omega

theorem reduced_at_six :
    (∀ k : ℕ, 6 ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)) ↔
      (¬ Admits 6 19) ∧ ∀ t ∈ reducedTests, ¬ Admits t (23*t/7) := by
  rw [tests_at_six]
  apply and_congr_right
  intro _
  constructor
  · intro h t ht
    exact h t (mem_filter.mp ht).1
  · intro h t ht cover
    have hseven : 7 ≤ t := by
      have hm := (mem_filter.mp ht).2
      exact hm.1
    have hr := (stronger_failure (by omega) cover (test_exceeds_target ht)).2.2
    exact h t (mem_filter.mpr ⟨ht,hr⟩) cover

end Mills018.Threshold
