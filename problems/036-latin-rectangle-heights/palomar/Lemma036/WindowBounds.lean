module

public import Lemma036.Proportions
public import Lemma036.Broad

@[expose] public section

open Real LatinRectangle
noncomputable section
namespace LatinFloor

variable {n k : ℕ} {a : ℝ}

/-- The upper theorem needs qk ≤ (q-1)(n-1), including the -1.
A fixed q = 4 suffices throughout this range. -/
theorem room_four (hn : 9 ≤ n) (hh : (k:ℝ) ≤ (6/π^2)*n) :
    4*k ≤ (4-1)*(n-1) := by
  have h₁ := mul_le_mul_of_nonneg_right cutoff_bounds.2.le (Nat.cast_nonneg (α := ℝ) n)
  have h₂ : 3*k ≤ 2*n := by
    have : (3:ℝ)*k ≤ 2*n := by linarith only [hh,h₁]
    exact_mod_cast this
  omega

theorem upper_four (hk : 2 ≤ k) (hn : 9 ≤ n) (hh : (k:ℝ) ≤ (6/π^2)*n) :
    ∃ R : Rectangle k n, (imbalance R : ℝ) ≤ 2^54*(n:ℝ)^3 := by
  obtain ⟨R,h⟩ := LatinGrid.broad_centers k n 4 hk (by decide) (room_four hn hh)
  refine ⟨R,?_⟩
  have he : (2:ℚ)^46 * ((4:ℕ):ℚ)^4 = 2^54 := by norm_num
  rw [he] at h
  exact_mod_cast h

/-- Attainment of the minimum is over the actual finite rectangles. -/
theorem best_rectangle (R : Rectangle k n) :
    ∃ B : Rectangle k n, (∀ S : Rectangle k n, imbalance B ≤ imbalance S) ∧
      imbalance B ≤ imbalance R := by
  classical
  have hi : Function.Injective (Rectangle.pos (k := k) (n := n)) := by
    intro B S h
    cases B
    cases S
    congr
  let : Fintype (Rectangle k n) := Fintype.ofInjective Rectangle.pos hi
  obtain ⟨B,_,h⟩ := Finset.exists_min_image Finset.univ imbalance ⟨R, Finset.mem_univ _⟩
  exact ⟨B, fun S => h S (Finset.mem_univ S), h R (Finset.mem_univ R)⟩

theorem finite_window (ha : a ≤ 6/π^2) (hn : 9 ≤ n)
    (h₃ : 3 ≤ a*n) (hk : 2 ≤ k) (hh : (k:ℝ) ≤ a*n) :
    (∀ R : Rectangle k n, (6/π^2-a)/12 * (n:ℝ)^3 ≤ (imbalance R : ℝ)) ∧
    ∃ B : Rectangle k n, (imbalance B : ℝ) ≤ 2^54*(n:ℝ)^3 ∧
      ∀ R : Rectangle k n, imbalance B ≤ imbalance R := by
  obtain ⟨S,hS⟩ := upper_four hk hn (hh.trans (mul_le_mul_of_nonneg_right ha (by positivity)))
  obtain ⟨B,hB,h⟩ := best_rectangle S
  refine ⟨proportion_bound (by omega) (by omega) hh h₃, B, ?_, hB⟩
  exact le_trans (by exact_mod_cast h) hS

end LatinFloor
end
