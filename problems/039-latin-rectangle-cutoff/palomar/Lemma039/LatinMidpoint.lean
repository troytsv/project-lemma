module

public import Lemma039.LatinProfile

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {m p : ℕ} [Fact p.Prime] {N : ℝ}

def midPrice (K N : ℝ) := 5 + K * scale K N + 32*N

theorem key_delta (f : Signal τ) (n : 0 ≤ N) (i : E × Bool) (a : E)
    (x u : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) (e : profile p f N i a x = u) :
    |x-u| ≤ eps p * scale f.K N := by
  have b : profile p f N i a 0 = 0 := by simp [profile,(f.ends a).1,control_ends.1]
  have h := profile_lip (p := p) f n i a 0 x
  rw [e,b,sub_zero,sub_zero,abs_of_nonneg lo,abs_sub_comm] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg (eps_pos p).le
    (scale_nonneg f.nonneg n)) hi)

/-- Midpoint expansion (6) with no hidden dependence on p. The full-pool
    rank equals the observed expected rank by Compatible.row_mid. -/
theorem midpoint_expansion (f : Signal τ) (n : 0 ≤ N) (i : E × Bool)
    (h : Balanced (profile p f N i) (choice p f N i)) (z : E → H m)
    (b : H m) (a : E) (s : ZMod p) :
    |mid z (choice p f N i) b a s -
      (score (theta b (z a)) s - eps p * f.G a (score (theta b (z a)) s))| ≤
      midPrice f.K N / width p := by
  let u := score (theta b (z a)) s
  let x := key z (choice p f N i) b a s
  let M := mid z (choice p f N i) b a s
  have hu : 0 ≤ u ∧ u ≤ 1 := folded_bounds _
  obtain ⟨x0,x1,eq⟩ : 0 ≤ x ∧ x ≤ 1 ∧ profile p f N i a x = u :=
    (h.quantile a).inv u hu.1 hu.2
  have xd := key_delta f n i a x u x0 x1 eq
  have lips : |eps p * (f.G a u - f.G a x)| ≤ (f.K * scale f.K N)/width p := by
    rw [abs_mul,abs_of_pos (eps_pos p),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left ((f.lip a u x).trans
      (mul_le_mul_of_nonneg_left xd f.nonneg)) (eps_pos p).le).trans ?_
    have k := mul_nonneg f.nonneg (scale_nonneg f.nonneg n)
    calc
      _ = eps p^2 * (f.K * scale f.K N) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (eps_sq p) k).trans (le_of_eq (by ring))
  have tiny := scaled_displacement p (probe_bound τ n i a)
    (show |control x| ≤ 32*1 by rw [mul_one]; exact control_bound _ x0 x1)
  rw [mul_one] at tiny
  have e : M - (u-eps p * f.G a u) = (M-x) + eps p*(f.G a u - f.G a x) -
      (probe τ N i a /width p) * control x := by
    unfold profile at eq
    linarith only [eq]
  change |M - (u-eps p * f.G a u)| ≤ _
  rw [e]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (mid_key h z b a s) lips)) tiny).trans ?_
  exact le_of_eq (by unfold midPrice; ring)

end LatinCalibration
end
