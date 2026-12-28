module

public import Lemma039.LatinDiscShifts
public import Mathlib.Data.Nat.Log

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def smooth (z : ZMod p → ℂ) (k : ℕ) := ∑ i, ‖hat z i * window p k i‖

theorem smooth_step (z : ZMod p → ℂ) {M V : ℝ} (hM : ∀ s, ‖z s‖ ≤ M) (hV : tv z ≤ V)
    (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) : smooth z k ≤ smooth z (k+k) + (M+V) := by
  have hw := window_gap z hM hV k hk hkp
  unfold smooth
  apply le_trans _ (add_le_add le_rfl hw)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have e : hat z i * window p k i = hat z i * window p (k+k) i +
      hat (shiftDiff z k) i * window p k i / 2 := by
    rw [diff_hat, window_step k hk]
    ring
  conv_lhs => rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
  rw [norm_div, Complex.norm_ofNat]
  exact half_le_self (norm_nonneg _)

theorem climb (z : ZMod p → ℂ) {M V : ℝ} (hM : ∀ s, ‖z s‖ ≤ M) (hV : tv z ≤ V)
    (a : ℕ) (ha : 2^a ≤ p) :
    spectral z ≤ smooth z (2^a) + (a:ℝ)*(M+V) := by
  induction a with
  | zero => simp [smooth, spectral, window_one]
  | succ a ih =>
    rw [pow_succ, mul_two] at ha ⊢
    have ht : 2^a ≤ p := by omega
    have hs := smooth_step z hM hV (2^a) (by positivity) ht
    rw [Nat.cast_succ]
    linarith only [ih ht, hs]

def levels (p : ℕ) : ℝ := Nat.log 2 p + (2:ℝ)
theorem levels_ge (p : ℕ) : 2 ≤ levels p := by
  rw [levels]
  exact le_add_of_nonneg_left (by positivity)

theorem bv (z : ZMod p → ℂ) {M V : ℝ} (hM : ∀ s, ‖z s‖ ≤ M) (hV : tv z ≤ V) :
    spectral z ≤ levels p * (M+V) := by
  have hm := (norm_nonneg _).trans (hM 0)
  have hv : 0 ≤ V := le_trans (sum_nonneg (fun _ _ => norm_nonneg _)) hV
  let a := Nat.log 2 p
  have ha : 2^a ≤ p := Nat.pow_log_le_self 2 (NeZero.ne p)
  have hk : 0 < 2^a := by positivity
  have hp : p < 2^a*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) p
  have ht : (p:ℝ)/((2^a:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hk), mul_comm]
    exact_mod_cast hp.le
  have hb : smooth z (2^a) ≤ 2*M := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (window_cs z (2^a) hk ha).trans ?_
    exact (mul_le_mul (square_budget z hM) ht (by positivity) (by positivity)).trans
      (by nlinarith [sq_nonneg M])
  refine (climb z hM hV a ha).trans ?_
  change _ ≤ ((a:ℝ)+2)*(M+V)
  linarith only [hb,hv]

end LatinDisc
