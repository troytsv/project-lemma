module
public import Mills018.Threshold.Sharper
public import Mills018.Threshold.Fifteen

@[expose] public section
open Finset
namespace Mills018.Threshold

theorem no_fourteen_364 : ¬ Admits 111 364 := by
  intro h
  have c := near_upper_111 (by decide) h (by decide)
  exact (by decide : ¬ 364 ≤ target 111) c

/-- The minimum number of blocks of size exactly 111 that cover all pairs on 364 points. -/
theorem exact_364_111 :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 364), (∀ i, (B i).card = 111) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 := by
  refine ⟨fifteen_blocks_364,?_⟩
  rintro b ⟨B,sz,h⟩
  by_contra! bad
  exact no_fourteen_364 ⟨b,by omega,B,fun i => (sz i).le,h⟩

def remainingTests := reducedTests.erase 111

theorem remaining_list : remainingTests =
    {15,19,23,27,36,40,44,48,61,65,69,86,90} := by
  rw [remainingTests,reduced_test_list]
  decide

theorem remaining_above {K : ℕ} (hK : 7 ≤ K) :
    (∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | Admits k v} (target k)) ↔
      ∀ t ∈ remainingTests, K ≤ t → ¬ Admits t (23*t/7) := by
  rw [reduced_above hK]
  constructor
  · intro h t ht
    exact h t (mem_erase.mp ht).2
  · intro h t ht hk
    by_cases eq : t = 111
    · subst t
      exact no_fourteen_364
    · exact h t (mem_erase.mpr ⟨eq,ht⟩) hk

theorem maximum_91 {k : ℕ} (hk : 91 ≤ k) :
    IsGreatest {v : ℕ | Admits k v} (target k) := by
  apply (remaining_above (K := 91) (by decide)).mpr _ k hk
  intro t ht lower
  rw [remaining_list] at ht
  simp only [mem_insert,mem_singleton] at ht
  omega

end Mills018.Threshold
