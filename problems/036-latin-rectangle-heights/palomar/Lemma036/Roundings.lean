module

public import Lemma036.Cubic

@[expose] public section

open Real LatinRectangle
noncomputable section
namespace LatinFloor

variable {a : ℝ} {n k : ℕ}

/-- At this width one extra row costs at most half of the gap in height.
The same estimate covers the entire interval up to the ceiling. -/
theorem ceiling_window (ha : 0 < a) (ht : a < 6/π^2)
    (hn : max (max 9 ⌈3/a⌉₊) ⌈2/(6/π^2-a)⌉₊ ≤ n)
    (hk : 2 ≤ k) (hh : k ≤ ⌈a*n⌉₊) :
    (∀ R : Rectangle k n, (6/π^2-a)/24 * (n:ℝ)^3 ≤ (imbalance R : ℝ)) ∧
    ∃ B : Rectangle k n, (imbalance B : ℝ) ≤ 2^54*(n:ℝ)^3 ∧
      ∀ R : Rectangle k n, imbalance B ≤ imbalance R := by
  let b : ℝ := (6/π^2 + a)/2
  have hb : b ≤ 6/π^2 := by unfold b; linarith
  have hgap : 2/(6/π^2-a) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  have hc := (div_le_iff₀ (sub_pos.mpr ht)).mp hgap
  have hstep : a*n + 1 ≤ b*n := by unfold b; linarith only [hc]
  obtain ⟨hn₉,hn₃,_⟩ := start_width ha (le_trans (le_max_left _ _) hn)
  have hceil : (k:ℝ) ≤ b*n :=
    (show (k:ℝ) ≤ (⌈a*n⌉₊:ℝ) by exact_mod_cast hh).trans
      ((Nat.ceil_lt_add_one (by positivity : 0 ≤ a*n)).le.trans hstep)
  rw [show (6/π^2-a)/24 = (6/π^2-b)/12 by unfold b; ring]
  exact finite_window hb hn₉ (by linarith only [hstep,hn₃]) hk hceil

/-- A single width threshold and pair of positive constants work for
the two conventional ways to round the height at a fixed ratio. -/
theorem rounded_cubic (a : ℝ) (ha : 0 < a) (ht : a < 6/π^2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, (k = ⌊a*n⌋₊ ∨ k = ⌈a*n⌉₊) →
        2 ≤ k ∧
        (∀ R : Rectangle k n, c*(n:ℝ)^3 ≤ (imbalance R : ℝ)) ∧
        ∃ B : Rectangle k n, (imbalance B : ℝ) ≤ C*(n:ℝ)^3 ∧
          ∀ R : Rectangle k n, imbalance B ≤ imbalance R := by
  refine ⟨(6/π^2-a)/24,2^54,div_pos (sub_pos.mpr ht) (by norm_num),by norm_num,
    max (max 9 ⌈3/a⌉₊) ⌈2/(6/π^2-a)⌉₊,?_⟩
  intro n hn k h
  have hf := (start_width ha (le_trans (le_max_left _ _) hn)).2.2
  have he := Nat.floor_le_ceil (a*n)
  obtain ⟨hk,hh⟩ : 2 ≤ k ∧ k ≤ ⌈a*n⌉₊ := by
    rcases h with rfl|rfl
    · exact ⟨hf,he⟩
    · exact ⟨hf.trans he,le_rfl⟩
  exact ⟨hk,ceiling_window ha ht hn hk hh⟩

end LatinFloor
end
