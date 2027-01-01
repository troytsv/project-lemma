import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- The sequence starts at index 4. Values at smaller indices play no role. -/
namespace CriticalJoin.Lines
set_option autoImplicit false
noncomputable section

def P (r : ℕ) : ℝ := (r : ℝ)^2 - r + 1

def b (r : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) (4/21)
    (fun n y => if n < 4 then 4/21
      else (1 + (n : ℝ) * ((n : ℝ) - 1) * y) / P (n+1)) r

def a (r : ℕ) : ℝ := (r : ℝ) - (r : ℝ)^2 * b r
def f (r : ℕ) : ℝ := a r + (r : ℝ) * b r
def D (r : ℕ) : ℝ := b (r-1) - b r
def C (r : ℕ) : ℝ := (1 - (r : ℝ) * b r) / P r

theorem b_four : b 4 = 4 / 21 := by rfl
theorem a_four : a 4 = 20 / 21 := by norm_num [a, b_four]
theorem f_four : f 4 = 12 / 7 := by norm_num [f, a_four, b_four]

theorem P_pos (r : ℕ) : 0 < P r := by
  unfold P
  nlinarith only [sq_nonneg ((r : ℝ) - 1/2)]

theorem normalize (r : ℕ) : a r + (r : ℝ)^2 * b r = r := by
  exact sub_add_cancel _ _

theorem b_next (n : ℕ) (hn : 4 ≤ n) :
    b (n+1) = (1 + (n : ℝ) * ((n : ℝ) - 1) * b n) / P (n+1) := by
  change (if n < 4 then (4 : ℝ)/21
      else (1 + (n : ℝ) * ((n : ℝ) - 1) * b n) / P (n+1)) = _
  rw [ite_eq_right (not_lt.mpr hn)]

theorem pred_cast {r : ℕ} (hr : 5 ≤ r) :
    ((r-1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]

theorem b_mul {r : ℕ} (hr : 5 ≤ r) :
    P r * b r = 1 + ((r : ℝ)-1) * ((r : ℝ)-2) * b (r-1) := by
  cases r with
  | zero => omega
  | succ n =>
    rw [b_next n (by omega), mul_div_cancel₀ _ (P_pos _).ne']
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    ring

theorem b_step {r : ℕ} (hr : 5 ≤ r) :
    b r = ((r : ℝ) - f (r-1)) / P r := by
  apply (eq_div_iff (P_pos r).ne').mpr
  rw [mul_comm, b_mul hr]
  unfold f a
  rw [pred_cast hr]
  ring

theorem a_step {r : ℕ} (hr : 5 ≤ r) :
    a r = a (r-1) + ((r : ℝ)-1) * (b (r-1) - b r) := by
  apply sub_eq_zero.mp
  calc
    _ = 1 + ((r : ℝ)-1) * ((r : ℝ)-2) * b (r-1) - P r * b r := by
      unfold a P
      rw [pred_cast hr]
      ring
    _ = 0 := sub_eq_zero.mpr (b_mul hr).symm

theorem f_step {r : ℕ} (hr : 5 ≤ r) : f r = f (r-1) + b r := by
  unfold f
  rw [a_step hr, pred_cast hr]
  ring

theorem P_D {r : ℕ} (hr : 5 ≤ r) :
    P r * D r = (2 * (r : ℝ)-1) * b (r-1) - 1 := by
  unfold D
  rw [mul_sub, b_mul hr]
  unfold P
  ring

theorem P_C (r : ℕ) : P r * C r = 1 - (r : ℝ) * b r := by
  exact mul_div_cancel₀ _ (P_pos r).ne'

theorem contact {r : ℕ} (hr : 5 ≤ r) :
    a r + ((r : ℝ)-1) * b r = a (r-1) + ((r : ℝ)-1) * b (r-1) := by
  rw [a_step hr]
  ring

/-- The exact difference, including contact at m = (r-1)L. -/
theorem line_gap {r : ℕ} (hr : 5 ≤ r) (L m : ℝ) :
    (a (r-1)*L + b (r-1)*m) - (a r*L + b r*m) = D r * (m - ((r : ℝ)-1)*L) := by
  rw [a_step hr]
  unfold D
  ring

end
end CriticalJoin.Lines
