import TriplePeriod

/-! Binary differences in the third power of the cyclic shift. -/
namespace TriplePeriod

open Finset
variable {n M : ℕ}

theorem bit_self (b : Bit) : b + b = 0 := by
  revert b
  decide

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  revert b
  decide

theorem word_self (x : Word n) : x + x = 0 := by
  funext i
  exact bit_self (x i)

theorem D_join (i j : ℕ) (x : Word n) :
    (D n ^ i) ((D n ^ j) x) = (D n ^ (i + j)) x := by
  rw [pow_add]
  rfl

theorem diffPow (a : ℕ) (x : Word n) :
    (D n ^ (2 ^ a)) x = move (3 * 2 ^ a) x + x := by
  induction a generalizing x with
  | zero =>
    simp only [pow_zero, pow_one, Nat.mul_one]
    exact D_apply _
  | succ a ih =>
    rw [pow_succ, Nat.mul_two, ← D_join, ih, ih, map_add, ← move_add, Nat.mul_add,
        add_assoc, ← add_assoc (move (3 * 2 ^ a) x), word_self, zero_add]

theorem self_shift (x : Word n) : move n x = x := by
  funext i
  simp

theorem periodPow (a : ℕ) : Period (3 * 2 ^ a) (2 ^ a) := by
  refine ⟨Nat.pow_pos (by decide), rfl, ?_⟩
  intro x
  rw [diffPow, self_shift, word_self]

theorem lastIndex (p : Period n M) (f : Word n →ₗ[Bit] Bit) (hf : f ≠ 0) :
    ∃ r : ℕ, r < M ∧ (∃ z : Word n, f ((D n ^ r) z) ≠ 0) ∧
      ∀ s : ℕ, r < s → ∀ z : Word n, f ((D n ^ s) z) = 0 := by
  classical
  let S := (range M).filter (fun r => ∃ z : Word n, f ((D n ^ r) z) ≠ 0)
  have start : ∃ z : Word n, f z ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have ne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr p.nz, by simpa using start⟩⟩
  obtain ⟨hr, hz⟩ := mem_filter.mp (max'_mem S ne)
  refine ⟨_, mem_range.mp hr, hz, ?_⟩
  intro s hs z
  by_cases small : s < M
  · by_contra hn
    exact (not_le.mpr hs) (le_max' S s (mem_filter.mpr ⟨mem_range.mpr small, z, hn⟩))
  · rw [show s = M + (s - M) by omega, ← D_join, p.nil, map_zero]

end TriplePeriod
