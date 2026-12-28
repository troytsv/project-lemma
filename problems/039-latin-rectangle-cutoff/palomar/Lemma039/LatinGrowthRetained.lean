module

public import Lemma039.LatinGrowthForecast
public import Lemma039.LatinGrowthMoment

@[expose] public section

open LatinPhase LatinSelect Finset
noncomputable section
namespace LatinGrowth

theorem signed_iff {k N : ℕ} (P : LatinGrid.Layout k N) (hk : 0 < k) (hn : 3 ≤ N)
    (m p : ℕ) (b : ℝ) :
    (m:ℝ)*p*energy P ≤ 9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*b ↔
    (m:ℝ)*p*moment P ≤ b := by
  have cp : 0 < N.choose 2 := Nat.choose_pos (by omega)
  have np : (0:ℝ) < (N:ℝ)-2 := by
    have t : (3:ℝ) ≤ N := by exact_mod_cast hn
    linarith only [t]
  rw [energy_moment P hk hn, mul_left_comm]
  exact mul_le_mul_iff_right₀ (by positivity)

theorem moment_nonneg {k N : ℕ} (P : LatinGrid.Layout k N) (hn : 3 ≤ N) :
    0 ≤ moment P := by
  have g : (3:ℝ) ≤ N := by exact_mod_cast hn
  have d : (0:ℝ) ≤ (N:ℝ)-2 := by linarith only [g]
  have e : (0:ℝ) ≤ (N:ℝ)-1 := by linarith only [g]
  unfold moment
  apply div_nonneg _ (by positivity)
  unfold orderedDeviation
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact le_rfl
  · apply sum_nonneg
    intro _ _
    split
    · exact le_rfl
    · exact sq_nonneg _

variable {a η G : ℝ} {m p q A : ℕ} [Fact p.Prime]

theorem full_enough (s : Stage a η m p q A) : 3 ≤ full (classes m a) p := by
  have bp := B_pos (show 0 < m by have := s.mod_ge; omega)
  have h : 2 ≤ classes m a := by have := s.below; omega
  have g : 2 ≤ half p := by unfold half; have := s.field; omega
  exact le_trans (by decide : 3 ≤ 2*2) (Nat.mul_le_mul h g)

/-- A use-site for the division-free energy premise, on the very array
    whose raw estimate was proved. The premise remains external. -/
theorem Forecast.for_layout (s : Forecast a η G m p q A)
    (P : LatinGrid.Layout (height m p) (full (classes m a) p))
    (raw : rawScore P ≤ rawUpper m p (classes m a))
    (signed : (m:ℝ)*p*energy P ≤ 9*(height m p:ℝ)^2 *
        ((full (classes m a) p).choose 2:ℝ)*((full (classes m a) p:ℝ)-2) *
        G^2*LatinDisc.levels p^2) {n : ℕ}
    (lo : forCeil (height m p) a ≤ n) (hi : n ≤ forFloor (height m p) a) :
    let Z := estimate p q (height m p) (full (classes m a) p) n
      (rawScore P) (Real.sqrt (moment P))
    Z ≤ 2/3*max (cutoff-a) 0 + η ∧
      (cutoff < a → (n:ℝ)*Z^256 ≤ constant q G^256) := by
  have hn := full_enough s.1
  refine s.2 n lo hi _ _ (raw_real P) raw (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (moment_nonneg P hn)]
  apply (signed_iff P s.1.widths.k_pos hn m p _).mp
  rw [← mul_assoc]
  exact signed

end LatinGrowth
end
