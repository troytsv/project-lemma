module

public import Lemma039.LatinRealizeBase

@[expose] public section

open Finset LatinPhase

namespace LatinRealize

/-- At each step choose one draw for the whole row. The current errors
    can be arbitrary since the weighted mixed term vanishes coordinatewise. -/
theorem choose_energy {I R P : Type*} [Fintype I] [DecidableEq R]
    (μ : Law I) (U : Finset R) (S : Finset P) (v : R → I → P → ℝ) {B : ℝ}
    (hz : ∀ r x, ∑ i, μ.w i * v r i x = 0)
    (hb : ∀ r x, ∑ i, μ.w i * (v r i x)^2 ≤ B) :
    ∃ a : R → I, (∀ r, 0 < μ.w (a r)) ∧ (∑ x ∈ S, (∑ r ∈ U, v r (a r) x)^2) ≤
      (U.card : ℝ) * S.card * B := by
  let support := univ.filter fun i => 0 < μ.w i
  have good {i : I} : i ∈ support ↔ 0 < μ.w i := by simp [support]
  have hn : support.Nonempty := by
    by_contra he
    have eq (j : I) : μ.w j = 0 := le_antisymm
      (le_of_not_gt (fun h => he ⟨j,good.mpr h⟩)) (μ.nonneg j)
    have h := μ.sum_one
    simp only [eq, sum_const_zero, zero_ne_one] at h
  have step (r : R) (x : P) (t : ℝ) :
      ∑ i, μ.w i * (v r i x + t)^2 ≤ t^2 + B := by
    calc
      _ = (∑ i, μ.w i * (v r i x)^2) + (∑ i, μ.w i * v r i x) * (2*t)
          + (∑ i, μ.w i) * t^2 := by
        rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        rw [hz r x, μ.sum_one, zero_mul, add_zero, one_mul, add_comm]
        exact add_le_add le_rfl (hb r x)
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := hn
    exact ⟨fun _ => i, fun _ => good.mp hi, by simp⟩
  | @insert r U hr ih =>
    obtain ⟨a, hpos, ha⟩ := ih
    let old (x : P) := ∑ s ∈ U, v s (a s) x
    let score (i : I) := ∑ x ∈ S, (v r i x + old x)^2
    obtain ⟨i, hip, hi⟩ := exists_min_image support score hn
    let a' (s : R) := if s = r then i else a s
    have hrow (x : P) :
        (∑ s ∈ insert r U, v s (a' s) x) = v r i x + old x := by
      rw [sum_insert hr, show a' r = i by simp [a']]
      apply congrArg (fun z => v r i x + z)
      apply sum_congr rfl
      intro s hs
      have hsr : s ≠ r := fun h => hr (h ▸ hs)
      simp [a', hsr]
    refine ⟨a', ?_, ?_⟩
    · intro s
      unfold a'
      split
      · exact good.mp hip
      · exact hpos s
    calc
      _ = score i := by
        apply sum_congr rfl
        intro x _
        rw [hrow]
      _ = (∑ j, μ.w j) * score i := by rw [μ.sum_one, one_mul]
      _ ≤ ∑ j, μ.w j * score j := by
        rw [sum_mul]
        apply sum_le_sum
        intro j _
        rcases (μ.nonneg j).eq_or_lt with eq|h
        · rw [← eq, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hi j (good.mpr h)) h.le
      _ = ∑ x ∈ S, ∑ j, μ.w j * (v r j x + old x)^2 := by
        simp only [score, mul_sum]
        rw [sum_comm]
      _ ≤ ∑ x ∈ S, ((old x)^2 + B) := sum_le_sum fun x _ => step r x (old x)
      _ = (∑ x ∈ S, (old x)^2) + (S.card : ℝ) * B := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) * S.card * B + (S.card : ℝ) * B := add_le_add ha le_rfl
      _ = _ := by
        rw [card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one]
        ring

end LatinRealize
