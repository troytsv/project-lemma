module

public import Lemma039.LatinShortIdentity
public import Lemma039.LatinRepairReference

@[expose] public section

/-! Scale the reference positions and pull back every real cut, including
exterior cuts. A reference position exactly at the cut is still counted. -/
noncomputable section
namespace LatinShort
variable {N n k : ℕ} {D : Finset (Fin N)}

def scaledZ (e : Enum D n) (Z : Fin k → Fin N → ℝ) (i : Fin k) (x : Fin n) : ℝ :=
  (n:ℝ)/N * Z i (label e x)

def scaledF (e : Enum D n) (F : Fin N → ℝ → ℝ) (x : Fin n) (u : ℝ) : ℝ :=
  F (label e x) ((N:ℝ)/n * u)

theorem scaled_edge (e : Enum D n) (Z : Fin k → Fin N → ℝ) (F : Fin N → ℝ → ℝ)
    {δ : ℝ} (hn : 0 < n) (edge : ∀ x u, |LatinRepair.count Z x u - F x u| ≤ δ) :
    ∀ x u, |LatinRepair.count (scaledZ e Z) x u - scaledF e F x u| ≤ δ := by
  intro x u
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (label e x).isLt
  have cut (i : Fin k) : scaledZ e Z i x ≤ u ↔ Z i (label e x) ≤ (N:ℝ)/n * u := by
    unfold scaledZ
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hN, le_div_iff₀ hn',
      mul_comm (n:ℝ), mul_comm u]
  have counts : LatinRepair.count (scaledZ e Z) x u =
      LatinRepair.count Z (label e x) ((N:ℝ)/n * u) := by
    unfold LatinRepair.count
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [cut i]
  rw [counts]
  exact edge (label e x) ((N:ℝ)/n * u)

theorem scaled_slope (e : Enum D n) (F : Fin N → ℝ → ℝ)
    {ρ : ℝ} (hn : 0 < n) (slope : ∀ x a b, a ≤ b → F x b - F x a ≤ ρ*(b-a)) :
    ∀ x a b, a ≤ b → scaledF e F x b - scaledF e F x a ≤
      (ρ * ((N:ℝ)/n)) * (b-a) := by
  intro x a b hab
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 ≤ (N:ℝ)/n := div_nonneg (Nat.cast_nonneg N) hn'.le
  unfold scaledF
  rw [mul_assoc ρ, mul_sub]
  exact slope (label e x) _ _ (mul_le_mul_of_nonneg_left hab hs)

end LatinShort
end
