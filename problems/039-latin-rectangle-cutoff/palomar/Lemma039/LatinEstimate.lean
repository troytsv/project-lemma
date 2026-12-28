module

public import Lemma039.LatinAdjust

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {m p : ℕ} [Fact p.Prime] {N : ℝ}

def allowance (N : ℝ) := 14 + 32*N
def crossPrice (K N : ℝ) := allowance N * (2*K + allowance N)
def pairPrice (K N : ℝ) := 2*crossPrice K N + 4/3
def totalPrice (K N : ℝ) := 2*crossPrice K N + 2

theorem allowance_nonneg (n : 0 ≤ N) : 0 ≤ allowance N := by unfold allowance; positivity

theorem perturbation (p : ℕ) [Fact p.Prime] (f : Signal τ) (n : 0 ≤ N) (i : E × Bool)
    (h : Balanced (profile p f N i) (choice p f N i))
    (z : E → H m) (b : H m) (a : E) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    |dev p z (choice p f N i) b a t - eps p * f.G a t| ≤ allowance N / width p := by
  have e : dev p z (choice p f N i) b a t - eps p * f.G a t =
      (cdf p z (choice p f N i) b a t - profile p f N i a t) +
      (probe τ N i a / width p) * control t := by
    unfold dev profile
    ring
  have small := scaled_displacement p (probe_bound τ n i a)
    (show |control t| ≤ 32*1 by rw [mul_one]; exact control_bound t lo hi)
  rw [mul_one] at small
  rw [e,allowance,add_div]
  exact (abs_add_le _ _).trans (add_le_add (cdf_close p h z b a t lo hi) small)

theorem square_approx (p : ℕ) [Fact p.Prime] (f : Signal τ) (n : 0 ≤ N) (i : E × Bool)
    (h : Balanced (profile p f N i) (choice p f N i)) (z : E → H m) (b : H m) (a c : E)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    |dev p z (choice p f N i) b a t * dev p z (choice p f N i) b c t -
      eps p^2 * (f.G a t * f.G c t)| ≤ crossPrice f.K N * eps p / width p := by
  let D := fun j => dev p z (choice p f N i) b j t
  let W := fun j => eps p * f.G j t
  have ep := (eps_pos p).le
  have d := wide p
  have k := f.nonneg
  have A := allowance_nonneg n
  have hd (j : E) : |D j - W j| ≤ allowance N / width p := perturbation p f n i h z b j t lo hi
  have hw (j : E) : |W j| ≤ eps p * f.K := by
    rw [show W j = eps p * f.G j t by rfl,abs_mul,abs_of_nonneg ep]
    exact mul_le_mul_of_nonneg_left (f.bound j t lo hi) ep
  have hdc : |D c| ≤ eps p * (f.K + allowance N) := by
    have small : allowance N / width p ≤ eps p * allowance N := by
      simpa only [div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right (width_inv p) A
    rw [← sub_add_cancel (D c) (W c), mul_add, add_comm (eps p*f.K)]
    exact (abs_add_le _ _).trans (add_le_add ((hd c).trans small) (hw c))
  have e : D a * D c - eps p^2 * (f.G a t * f.G c t) =
      (D a - W a) * D c + W a * (D c - W c) := by unfold W; ring
  change |D a * D c - eps p^2 * (f.G a t * f.G c t)| ≤ _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (hd a) hdc (abs_nonneg _) (div_nonneg A d.le))
    (mul_le_mul (hw a) (hd c) (abs_nonneg _) (mul_nonneg ep k))).trans ?_
  exact le_of_eq (by unfold crossPrice; ring)

theorem eps_projection (p : ℕ) [Fact p.Prime] (τ : E → E) (a c : E) :
    |eps p^2 * (projection τ a c / 3) - projection τ a c / (3*width p)| ≤
      (2/3)*eps p / width p := by
  rw [show eps p^2 * (projection τ a c / 3) - projection τ a c / (3*width p) =
    (eps p^2 - 1/width p) * projection τ a c / 3 by ring,
    abs_div, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  refine (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
    (projection_bound τ a c)).trans (eps_err p)) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  exact le_of_eq (by ring)

end LatinCalibration
end
