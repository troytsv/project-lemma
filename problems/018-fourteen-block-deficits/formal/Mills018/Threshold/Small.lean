module

public import Mills018.Threshold.SmallSeeds

@[expose] public section
open Finset L14

namespace Mills018.Threshold

/-- Replace each point by q copies. Every original point has a block when v ≥ 2. -/
theorem admits_replicate {k v : ℕ} (hv : 2 ≤ v) (h : Admits k v) (q : ℕ) :
    Admits (q*k) (q*v) := by
  classical
  obtain ⟨s,n,meet,mass,cap⟩ := counts_of_cover hv h
  let use (p : s) (i : Fin 14) : Bool := decide (i ∈ p.val)
  have expand (f : Edge → ℕ) : (∑ p : s, f p.val) = ∑ p ∈ s, f p :=
    (Finset.sum_subtype s (fun _ => Iff.rfl) f).symm
  refine cover_of_types use (fun p => q*n p.val) ?_ ?_ ?_
  · rw [← Finset.mul_sum, expand n, mass]
  · intro i
    rw [sum_filter]
    simp only [use, decide_eq_true_eq]
    have eq (p : s) : (if i ∈ p.val then q*n p.val else 0) =
        q*(if i ∈ p.val then n p.val else 0) := by split <;> simp_all
    simp only [eq]
    rw [← Finset.mul_sum, expand (fun p => if i ∈ p then n p else 0)]
    exact Nat.mul_le_mul_left q (cap i)
  · intro p r
    obtain ⟨i,hi⟩ := meet p.val p.property r.val r.property
    exact ⟨i, by simpa [use] using (mem_inter.mp hi).1, by simpa [use] using (mem_inter.mp hi).2⟩

def maximalResidue (k : ℕ) : Prop :=
  k%21 = 2 ∨ k%21 = 6 ∨ k%21 = 15 ∨ k%21 = 19

instance (k : ℕ) : Decidable (maximalResidue k) := by unfold maximalResidue; infer_instance

/-- The residual capacities that need their own upper-bound checks after replication. -/
def maximalTests : Finset ℕ :=
  (range 450).filter fun k => 7 ≤ k ∧ k < 75*(23*k%7) ∧ maximalResidue k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem maximal_tests_card : maximalTests.card = 48 := by decide

private theorem test_membership {k : ℕ} :
    k ∈ maximalTests ↔ k < 450 ∧ 7 ≤ k ∧ k < 75*(23*k%7) ∧ maximalResidue k := by
  unfold maximalTests
  rw [mem_filter, mem_range]

theorem maximal_test_le {k : ℕ} (hk : k ∈ maximalTests) : k ≤ 363 := by
  obtain ⟨_,_,hr,hm⟩ := test_membership.mp hk
  rcases hm with h | h | h | h <;> omega

private theorem test_mem {k : ℕ} (hk : 7 ≤ k) (hr : k < 75*(23*k%7))
    (hm : maximalResidue k) : k ∈ maximalTests := by
  have hmod := Nat.mod_lt (23*k) (by decide : 0 < 7)
  exact test_membership.mpr ⟨by omega, hk, hr, hm⟩

private theorem test_conditions {k : ℕ} (h : k ∈ maximalTests) :
    7 ≤ k ∧ k%21 ∈ exceptional := by
  obtain ⟨_,hk,_,hm⟩ := test_membership.mp h
  refine ⟨hk, ?_⟩
  rcases hm with hm | hm | hm | hm <;> simp [exceptional, hm]

theorem residual_to_test {k : ℕ} (hk : 7 ≤ k) (he : k%21 ∈ exceptional)
    (hr : k < 75*(23*k%7)) :
    ∃ t ∈ maximalTests, ∃ q : ℕ, k ≤ t ∧ t = q*k ∧ 23*t/7 = q*(23*k/7) := by
  simp only [exceptional, mem_insert, mem_singleton] at he
  rcases he with h | h | h | h | h | h | h | h | h
  · refine ⟨2*k, test_mem (by omega) (by omega) (Or.inl (by omega)),2,by omega,rfl,by omega⟩
  · exact ⟨k, test_mem hk hr (Or.inl h),1,le_rfl,by simp,by simp⟩
  · exact ⟨k, test_mem hk hr (Or.inr (Or.inl h)),1,le_rfl,by simp,by simp⟩
  · omega
  · refine ⟨4*k, test_mem (by omega) (by omega) (Or.inl (by omega)),4,by omega,rfl,by omega⟩
  · omega
  · exact ⟨k, test_mem hk hr (Or.inr (Or.inr (Or.inl h))),1,le_rfl,by simp,by simp⟩
  · refine ⟨2*k, test_mem (by omega) (by omega) (Or.inr (Or.inr (Or.inl (by omega)))),
      2,by omega,rfl,by omega⟩
  · exact ⟨k, test_mem hk hr (Or.inr (Or.inr (Or.inr h))),1,le_rfl,by simp,by simp⟩

/-- A residual witness produces a tested witness at a capacity at least as large. -/
theorem replicate_to_maximal_test {k : ℕ} (hk : 7 ≤ k) (he : k%21 ∈ exceptional)
    (hr : k < 75*(23*k%7)) (h : Admits k (23*k/7)) :
    ∃ t ∈ maximalTests, k ≤ t ∧ Admits t (23*t/7) := by
  obtain ⟨t,ht,q,hkt,htq,hfloor⟩ := residual_to_test hk he hr
  refine ⟨t,ht,hkt,?_⟩
  rw [hfloor, htq]
  exact admits_replicate (by omega) h q

theorem test_exceeds_target {k : ℕ} (h : k ∈ maximalTests) : target k < 23*k/7 := by
  have ⟨hk,he⟩ := test_conditions h
  unfold target
  rw [ite_eq_left he]
  omega

/-- Given the numerical failure conditions, the formula from capacity seven onward is equivalent
to ruling out a cover at the fractional floor for each of the 48 test capacities. -/
theorem finite_max_iff
    (failure : ∀ {k v : ℕ}, 6 ≤ k → Admits k v → target k < v →
      v = 23*k/7 ∧ k%21 ∈ exceptional ∧ k < 75*(23*k%7)) :
    (∀ k : ℕ, 7 ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)) ↔
      ∀ t ∈ maximalTests, ¬ Admits t (23*t/7) := by
  constructor
  · intro all t ht hc
    exact (not_le.mpr (test_exceeds_target ht)) ((all t (test_conditions ht).1).2 hc)
  · intro tests k hk
    have h6 : 6 ≤ k := by omega
    refine ⟨target_attainable h6, ?_⟩
    intro v hv
    by_contra! bad
    obtain ⟨rfl,he,hr⟩ := failure h6 hv bad
    obtain ⟨t,ht,_,hc⟩ := replicate_to_maximal_test hk he hr hv
    exact tests t ht hc

/-- Capacity six requires only the published exclusion of nineteen points. -/
theorem finite_max_iff_at_six
    (failure : ∀ {k v : ℕ}, 6 ≤ k → Admits k v → target k < v →
      v = 23*k/7 ∧ k%21 ∈ exceptional ∧ k < 75*(23*k%7)) :
    (∀ k : ℕ, 6 ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)) ↔
      (¬ Admits 6 19) ∧ ∀ t ∈ maximalTests, ¬ Admits t (23*t/7) := by
  constructor
  · intro all
    refine ⟨?_, (finite_max_iff failure).mp (fun k hk => all k (by omega))⟩
    intro h
    have hle := (all 6 (by decide)).2 h
    exact (by decide : ¬ 19 ≤ target 6) hle
  · rintro ⟨six,tests⟩ k hk
    by_cases h7 : 7 ≤ k
    · exact (finite_max_iff failure).mpr tests k h7
    have eq : k = 6 := by omega
    subst k
    refine ⟨target_attainable hk, ?_⟩
    intro v hv
    by_contra! bad
    have h19 : v = 19 := (failure hk hv bad).1
    exact six (h19 ▸ hv)

end Mills018.Threshold
