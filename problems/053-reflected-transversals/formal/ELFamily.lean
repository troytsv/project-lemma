import ELSplit

namespace CriticalJoin.Greedy
open Finset RealPrice Restrict Lift
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

/-- Fix one row at a time. No incidence outside the current target is lost,
and every original ID retains its mass separately, against any test function. -/
theorem split_family (nn : ∀ i ∈ I, 0 ≤ x i)
    (hx : ∀ a ∈ W, 1 ≤ ∑ i ∈ I, if a ∈ F i then x i else 0) :
    ∃ (J : Finset (ID ι)) (G : ID ι → Finset α) (y : ID ι → ℝ),
      (∀ z ∈ J, z.1 ∈ I ∧ G z ⊆ F z.1) ∧ (∀ z ∈ J, 0 ≤ y z) ∧
      (∀ f : ι → ℝ, (∑ z ∈ J, f z.1 * y z) = ∑ i ∈ I, f i * x i) ∧
      ExactLoad J G W y ∧ ∀ b, b ∉ W → row J G y b = row I F x b := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨I.image start, fun z => F z.1, fun z => x z.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact ⟨hi, Subset.rfl⟩
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact nn i hi
    · intro f
      rw [sum_image start_inj.injOn]
      rfl
    · intro a ha
      exact (notMem_empty a ha).elim
    · intro b _
      unfold row
      rw [sum_image start_inj.injOn]
      rfl
  | @insert a U ha ih =>
    obtain ⟨J, G, y, parent, hy, moments, units, outside⟩ :=
      ih (fun b hb => hx b (mem_insert_of_mem hb))
    let q := row J G y a
    have lower : 1 ≤ q := by
      unfold q
      rw [outside a ha]
      exact hx a (mem_insert_self _ _)
    have pos : 0 < q := lt_of_lt_of_le zero_lt_one lower
    let r := 1 / q
    have l : 0 ≤ r := div_nonneg zero_le_one pos.le
    have u : r ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using lower)
    refine ⟨children J, sets G a, weights G y a r, ?_, nonneg J G y a r hy l u, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hw, e⟩ := child_cases hz
      rcases e with rfl | rfl
      · exact parent w hw
      · exact ⟨(parent w hw).1, Subset.trans (erase_subset a (G w)) (parent w hw).2⟩
    · intro f
      exact (preserve J G y a r f).trans (moments f)
    · intro b hb
      change row (children J) (sets G a) (weights G y a r) b = 1
      rcases mem_insert.mp hb with h | h
      · subst b
        rw [here]
        exact div_mul_cancel₀ (1 : ℝ) pos.ne'
      · have hba : b ≠ a := fun e => ha (e ▸ h)
        rw [elsewhere J G y a r b hba]
        exact units b h
    · intro b hb
      have hba : b ≠ a := fun e => hb (mem_insert.mpr (Or.inl e))
      exact (elsewhere J G y a r b hba).trans (outside b fun h => hb (mem_insert_of_mem h))

end CriticalJoin.Greedy
