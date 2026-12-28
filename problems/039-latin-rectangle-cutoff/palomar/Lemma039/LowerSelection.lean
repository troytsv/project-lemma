module

public import Lemma039.SelectionSpec
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter LatinRectangle
noncomputable section
namespace LatinSelect

/-- The unnormalised inequality (1a), restricted to the physical range. -/
def Spectral : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → k ≤ n → ∀ L : Rectangle k n,
    (n : ℝ)^3 / 12 * (cutoff - (k : ℝ) / n) +
      (n : ℝ) * ((k : ℝ) - 3) / 24 ≤ (imbalance L : ℝ)

private theorem two_row {n : ℕ} (hn : 2 ≤ n) : Nonempty (Rectangle 2 n) := by
  let : NeZero n := ⟨by omega⟩
  let shift : Fin 2 → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  refine ⟨⟨fun i => Equiv.addRight (shift i), ?_⟩⟩
  intro u i j h
  change u + shift i = u + shift j at h
  have e : shift i = shift j := add_left_cancel h
  have hv := congrArg (@Fin.val n) e
  exact Fin.ext hv

variable {a : ℝ}

private theorem eventually_room (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 3 ≤ a * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / a)
  refine (eventually_ge_atTop (max 2 N)).mono ?_
  intro n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 2 N).trans hn
  refine ⟨(le_max_left 2 N).trans hn, ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp (hN.le.trans hNn)

theorem eventually_feasible (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ a * n ∧
      Nonempty (Rectangle k n) := by
  refine (eventually_room ha).mono ?_
  rintro n ⟨hn, hh⟩
  exact ⟨2, le_rfl, le_trans (by norm_num : ((2 : ℕ) : ℝ) ≤ 3) hh, two_row hn⟩

/-- Recenter as in LatinFloor.recentered. Keeping both slack terms
removes the small-height loss even for k = 2 once a*n ≥ 3. -/
theorem spectral_uniform (hs : Spectral) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ a * n →
      ∀ L : Rectangle k n, (cutoff - a) / 12 * (n : ℝ)^3 ≤ (imbalance L : ℝ) := by
  refine (eventually_room ha).mono ?_
  rintro n ⟨hn, hh⟩ k hk hkn L
  have hwidth : k ≤ n := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective _ (L.distinctColumns ⟨0, by omega⟩)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith only [hn']
  have h₁ : 0 ≤ 2 * (n : ℝ) - 1 := by linarith only [hn']
  have h₂ := sub_nonneg.mpr hkn
  have h₃ := sub_nonneg.mpr hh
  have hslack : 0 ≤ (n : ℝ) / 24 *
      ((2 * (n : ℝ) - 1) * (a * n - k) + (a * n - 3)) := by positivity
  refine le_trans (le_add_of_nonneg_right hslack) ?_
  refine le_trans (le_of_eq ?_) (hs hk hwidth L)
  field_simp
  ring

theorem eventually_score_lower (hs : Spectral) (ha : 0 < a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ a * n → ∀ L : Rectangle k n, (cutoff - a) / 12 - ε ≤ score L := by
  intro ε hε
  refine ((eventually_room ha).and (spectral_uniform hs ha)).mono ?_
  rintro n ⟨⟨hn, _⟩, h⟩ k hk hkn L
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold score
  exact (sub_le_self _ hε.le).trans ((le_div_iff₀ (pow_pos hnpos 3)).mpr (h k hk hkn L))

theorem uniform_below (hs : Spectral) (ha : 0 < a) (hlt : a < cutoff) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ a * n → ∀ L : Rectangle k n, c * (n : ℝ)^3 ≤ (imbalance L : ℝ) :=
  ⟨(cutoff - a) / 12, div_pos (sub_pos.mpr hlt) (by norm_num), spectral_uniform hs ha⟩

end LatinSelect
end
