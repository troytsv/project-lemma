module

public import Lemma039.LatinPhaseAverage

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

def rawLine (r : ZMod p) (a c : H m) : ℝ :=
  rowMean m (fun b => lineMean r (raw (theta b a) (theta b c)))

def rawSquare (p : ℕ) [NeZero p] (a c : H m) : ℝ :=
  rowMean m (fun b => squareMean (p := p) (raw (theta b a) (theta b c)))

omit [Fact p.Prime] in
theorem kernel_mean (a c : H m) :
    rowMean m (fun b => kernel (theta b a) (theta b c)) = indicator a c := K_mean a c

theorem regular_class_exact {r : ZMod p} (hr : r ≠ 0) (hne : r ≠ 1)
    (hm : r ≠ -1) (a c : H m) :
    (width p)^2*(rawLine r a c - rawSquare p a c) =
      p*indicator a c - indicator (times p a) (times p c) / p := by
  have h := congrArg (rowMean m) (funext fun b => line_exact hr hne hm (theta b a) (theta b c))
  simp only [rowMean_mul, rowMean_sub, rowMean_div, scaled_kernel,
    kernel_mean, K_mean] at h
  exact h

theorem diagonal_class_exact (hp : 5 ≤ p) (a c : H m) :
    (width p)^2*(rawLine (1:ZMod p) a c - rawSquare p a c) =
      p*indicator a c - indicator (times p a) (times p c) / p +
        2*width p * (delta (times p a) (times p c) / 6 / p - p*(delta a c / 6)) := by
  have h := congrArg (rowMean m) (funext fun b => same_base_exact hp (theta b a) (theta b c))
  simp only [rowMean_add, rowMean_mul, rowMean_sub, rowMean_div, scaled_kernel,
    kernel_mean, K_mean, scaled_diff_mean, beta_diff_mean] at h
  exact h

theorem class_diagonal_error (hp : 5 ≤ p) {a c : H m} (hac : a ≠ c) :
    |width p * (rawLine (1 : ZMod p) a c - 1/3)| ≤ 2 := by
  have h := rowMean_abs (m := m) (f := fun b =>
    width p * (lineMean (1 : ZMod p) (raw (theta b a) (theta b c)) -
    (1/3 - 2*beta (theta b a - theta b c))))
    (fun b _ => diagonal_error hp (theta b a) (theta b c))
  simp only [rowMean_mul, rowMean_sub, rowMean_const, beta_diff_mean, delta, ite_eq_right hac,
    zero_div, mul_zero, sub_zero] at h
  exact h

theorem class_regular_error (hp : 5 ≤ p) {r : ZMod p} (hr : r ≠ 0)
    (hne : r ≠ 1) (hm : r ≠ -1) (a c : H m) :
    |(width p)^2*(rawLine r a c - rawSquare p a c - indicator a c / width p)| ≤ 1 := by
  have h := rowMean_abs (m := m) (f := fun b =>
    (width p)^2 * (lineMean r (raw (theta b a) (theta b c)) -
      squareMean (p := p) (raw (theta b a) (theta b c)) - K b a c / width p))
    (fun b _ => line_error hp hr hne hm (theta b a) (theta b c))
  simp only [rowMean_mul, rowMean_sub, rowMean_div, K_mean] at h
  exact h

theorem coprime_class_exact (hp : 5 ≤ p) (hu : p.Coprime m) {r : ZMod p}
    (hr : r ≠ 0) (hm : r ≠ -1) (a c : H m) (hd : r = 1 → a ≠ c) :
    rawLine r a c - rawSquare p a c = (p+1:ℝ) / (p * width p) * indicator a c := by
  have h : (width p)^2*(rawLine r a c - rawSquare p a c) =
      p*indicator a c - indicator a c / p := by
    by_cases h1 : r = 1
    · rw [h1, diagonal_class_exact hp, indicator_times hu, delta_times hu]
      simp [delta,hd h1]
    · rw [regular_class_exact hr h1 hm, indicator_times hu]
  have hw := (width_pos (Fact.out : p.Prime).one_lt).ne'
  have h0 : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  rw [h]
  field_simp
  rw [width]
  ring

end LatinPhase
end
