module

public import Lemma039.WindowBounds

@[expose] public section

open Real LatinRectangle
noncomputable section
namespace LatinFloor

variable {n k : ℕ} {a : ℝ}

/-- An explicit common start for the whole unrounded range. -/
theorem start_width (ha : 0 < a) (hn : max 9 ⌈3/a⌉₊ ≤ n) :
    9 ≤ n ∧ 3 ≤ a*n ∧ 2 ≤ ⌊a*n⌋₊ := by
  have h : (3:ℝ)/a ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  have h₃ : 3 ≤ a*n := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp h
  have h₂ := Nat.lt_floor_add_one (a*n)
  have hf : (2:ℝ) ≤ (⌊a*n⌋₊:ℝ) := by linarith
  exact ⟨le_trans (le_max_left _ _) hn,h₃,by exact_mod_cast hf⟩

theorem cubic_constants (ha : 0 < a) (ht : a < 6/π^2)
    (hn : max 9 ⌈3/a⌉₊ ≤ n) (hk : 2 ≤ k) (hh : (k:ℝ) ≤ a*n) :
    (∀ R : Rectangle k n, (6/π^2-a)/12 * (n:ℝ)^3 ≤ (imbalance R : ℝ)) ∧
    ∃ B : Rectangle k n, (imbalance B : ℝ) ≤ 2^54*(n:ℝ)^3 ∧
      ∀ R : Rectangle k n, imbalance B ≤ imbalance R :=
  finite_window ht.le (start_width ha hn).1 (start_width ha hn).2.1 hk hh

/-- Two positive constants independent of both k and n.
The upper witness is a minimizer of the original rational score. -/
theorem uniform_cubic (a : ℝ) (ha : 0 < a) (ht : a < 6/π^2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ a*n →
        (∀ R : Rectangle k n, c*(n:ℝ)^3 ≤ (imbalance R : ℝ)) ∧
        ∃ B : Rectangle k n, (imbalance B : ℝ) ≤ C*(n:ℝ)^3 ∧
          ∀ R : Rectangle k n, imbalance B ≤ imbalance R := by
  refine ⟨(6/π^2-a)/12,2^54,div_pos (sub_pos.mpr ht) (by norm_num),by norm_num,
    max 9 ⌈3/a⌉₊,?_⟩
  intro n hn k hk hh
  exact cubic_constants ha ht hn hk hh

end LatinFloor
end
