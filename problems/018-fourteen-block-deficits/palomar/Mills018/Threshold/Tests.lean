module
public import Mills018.Threshold.Maximum
public import Mills018.Threshold.Small

@[expose] public section
open Finset
namespace Mills018.Threshold

/-- For every proposed threshold at least seven, only the listed capacities at or above
that threshold can determine whether the formula holds from there onward. -/
theorem tests_above {K : ℕ} (hK : 7 ≤ K) :
    (∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)) ↔
      ∀ t ∈ maximalTests, K ≤ t → ¬ Admits t (23*t/7) := by
  constructor
  · intro all t ht hKt cover
    exact (not_le.mpr (test_exceeds_target ht)) ((all t hKt).2 cover)
  · intro tests k hk
    refine ⟨target_attainable (by omega), ?_⟩
    intro v hv
    by_contra! bad
    obtain ⟨rfl,he,hr⟩ := failure_conditions (by omega) hv bad
    obtain ⟨t,ht,hkt,cover⟩ := replicate_to_maximal_test (by omega) he hr hv
    exact tests t ht (hk.trans hkt) cover

theorem tests_at_six :
    (∀ k : ℕ, 6 ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)) ↔
      (¬ Admits 6 19) ∧ ∀ t ∈ maximalTests, ¬ Admits t (23*t/7) :=
  finite_max_iff_at_six failure_conditions

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem test_list : maximalTests =
    {15,19,23,27,36,40,44,48,57,61,65,69,78,82,86,90,99,103,107,111,120,124,128,132,
     141,145,149,153,166,170,174,187,191,195,208,212,216,233,237,254,258,275,279,296,
     300,321,342,363} := by decide

end Mills018.Threshold
