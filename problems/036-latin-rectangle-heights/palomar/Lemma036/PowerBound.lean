module

public import Lemma036.Display

@[expose] public section

open Finset
namespace LatinGrid

private def rhoPotential (S x : ℚ) := S^2 + S*(S-x) + (S-x)^2

private theorem rho_step {S x : ℚ} (hs : 0 < S) (hx : 0 ≤ x) (h : x+1 ≤ S) :
    (1 + 1/S) * rhoPotential S (x+1) ≤ rhoPotential S x := by
  have he : 1 + 1/S = (S+1)/S := by rw [add_div, div_self hs.ne']
  rw [he, div_mul_eq_mul_div₀, div_le_iff₀ hs]
  calc
    _ = rhoPotential S x * S - ((x+1)*(S-x) + (S-x-1)) := by
      unfold rhoPotential
      ring
    _ ≤ _ := sub_le_self _ (add_nonneg
      (mul_nonneg (by positivity) (by linarith only [h])) (by linarith only [h]))

/-- A quadratic potential bounds the whole progression, including its endpoint. -/
theorem rho_pow_bound {s a : ℕ} (hs : 0 < s) (ha : a ≤ s) :
    (1 + 1/(s:ℚ))^a ≤ 3 := by
  let r : ℚ := 1 + 1/(s:ℚ)
  have hr : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have hi (i : ℕ) (h : i ≤ s) : r^i * rhoPotential s i ≤ 3*(s:ℚ)^2 := by
    induction i with
    | zero =>
      unfold rhoPotential
      exact le_of_eq (by rw [pow_zero, Nat.cast_zero]; ring)
    | succ i ih =>
      have step := rho_step (show 0 < (s:ℚ) by positivity)
        (Nat.cast_nonneg (α:=ℚ) i) (by exact_mod_cast h)
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      exact (mul_le_mul_of_nonneg_left step (pow_nonneg (zero_le_one.trans hr) i)).trans
        (ih (by omega))
  have h3 : r^s ≤ 3 := by
    apply (mul_le_mul_iff_left₀ (show 0 < (s:ℚ)^2 by positivity)).mp
    simpa [rhoPotential] using hi s le_rfl
  exact (pow_le_pow_right₀ hr ha).trans h3

theorem rho_pow_lower {s : ℕ} (hs : 0 < s) :
    2 ≤ (1 + 1/(s:ℚ))^s := by
  let d : ℚ := 1/(s:ℚ)
  have hd : 0 ≤ d := by unfold d; positivity
  have hi (i : ℕ) : 1 + (i:ℚ)*d ≤ (1+d)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hp : 1 ≤ (1+d)^i := one_le_pow₀ (le_add_of_nonneg_right hd)
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_right hp hd]
  calc
    (2:ℚ) = 1 + (s:ℚ)*d := by
      unfold d
      rw [← mul_div_assoc, mul_one, div_self (by positivity : (s:ℚ) ≠ 0)]
      norm_num
    _ ≤ _ := hi s

private theorem rho_diff_le {s a b : ℕ} (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ a) :
    (1 + 1/(s:ℚ))^a - (1 + 1/(s:ℚ))^b ≤
      (3 * (1/(s:ℚ))) * ((a:ℚ)-b) := by
  induction a with
  | zero =>
    have e : b = 0 := by omega
    simp [e]
  | succ a ih =>
    by_cases e : b = a.succ
    · simp [e]
    have h : a ≤ s := by omega
    have step := mul_le_mul_of_nonneg_right (rho_pow_bound hs h)
      (show 0 ≤ 1/(s:ℚ) by positivity)
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih (by omega) (by omega), step]

private theorem rho_diff_sq {s a b : ℕ} (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ s) :
    ((1 + 1/(s:ℚ))^a - (1 + 1/(s:ℚ))^b)^2 ≤
      (3 * (1/(s:ℚ)))^2 * ((a:ℚ)-b)^2 := by
  let r : ℚ := 1 + 1/(s:ℚ)
  have hr : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have go (i j : ℕ) (hi : i ≤ s) (hj : j ≤ i) :
      (r^i - r^j)^2 ≤ (3 * (1/(s:ℚ)))^2 * ((i:ℚ)-j)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_right₀ hr hj))
      (rho_diff_le hs hi hj) 2
  rcases le_total b a with h|h
  · exact go a b ha h
  · calc
      _ = (r^b - r^a)^2 := by unfold r; ring
      _ ≤ _ := go b a hb h
      _ = _ := by ring

private theorem rho_pair {X Y : ℚ} (hx : 1 ≤ X) (hy : 1 ≤ Y) :
    X/Y + Y/X ≤ 2 + (X-Y)^2 := by
  have hx' : 0 < X := by linarith
  have hy' : 0 < Y := by linarith
  calc
    _ = 2 + (X-Y)^2 / (X*Y) := by field_simp; ring
    _ ≤ _ := by
      refine add_le_add le_rfl ((div_le_iff₀ (mul_pos hx' hy')).mpr ?_)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le hx hy) (sq_nonneg (X-Y))

variable {α : Type} [Fintype α] [Nonempty α]

theorem double_variance (f : α → ℚ) :
    avg (fun u => avg (fun v => (f u - f v)^2)) = 2 * variance f := by
  let g (u : α) := f u - avg f
  have hz : avg g = 0 := center_zero f
  have he (u v : α) : (f u - f v)^2 = g u^2 - (2*g u)*g v + g v^2 := by
    unfold g
    ring
  simp only [he, ave_add, ave_sub, ave_mul, ave_const, hz, mul_zero, sub_zero]
  exact (two_mul (variance f)).symm

/-- Two independently uniform samples of a single bounded coordinate. -/
theorem symm_power_moment {s : ℕ} (hs : 0 < s) (f : α → ℕ) (hf : ∀ u, f u ≤ s) :
    avg (fun u => avg (fun v =>
      (1 + 1/(s:ℚ))^(f u) / (1 + 1/(s:ℚ))^(f v))) ≤
      1 + 9 * variance (fun u => (f u : ℚ)) / (s:ℚ)^2 := by
  let r : ℚ := 1 + 1/(s:ℚ)
  let c : ℚ := 3 * (1/(s:ℚ))
  let h (u v : α) := r^(f u) / r^(f v)
  let g (u : α) := (f u : ℚ)
  have hr : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have hp (u : α) : 1 ≤ r^(f u) := one_le_pow₀ hr
  have point (u v : α) : h u v + h v u ≤ 2 + c^2 * (g u - g v)^2 :=
    (rho_pair (hp u) (hp v)).trans (add_le_add le_rfl (rho_diff_sq hs (hf u) (hf v)))
  have hm := ave_mono (fun u => ave_mono (fun v => point u v))
  simp only [ave_add, ave_mul, ave_const] at hm
  rw [← ave_comm h, double_variance g] at hm
  change avg (fun u => avg (h u)) ≤ 1 + 9 * variance g / (s:ℚ)^2
  apply (mul_le_mul_iff_right₀ (show (0:ℚ) < 2 by decide)).mp
  rw [two_mul]
  refine hm.trans_eq ?_
  unfold c
  field_simp; ring

end LatinGrid
