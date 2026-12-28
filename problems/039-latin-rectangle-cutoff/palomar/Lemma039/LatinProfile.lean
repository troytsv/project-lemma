module

public import Lemma039.LatinGram
public import Lemma039.LatinProduct
public import Lemma039.LatinEpsilon

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] [DecidableEq E] {τ : E → E}
  {m p : ℕ} [Fact p.Prime] {N : ℝ}

def profile (p : ℕ) (f : Signal τ) (N : ℝ) (i : E × Bool) (a : E) (t : ℝ) :=
  t + eps p * f.G a t + (probe τ N i a / width p) * control t

def choice (p : ℕ) (f : Signal τ) (N : ℝ) (i : E × Bool) (a : E) :=
  quant (profile p f N i a)

theorem choice_sym (p : ℕ) (ht : Function.Involutive τ) (f : Signal τ) (N : ℝ)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (i : E × Bool) :
    Compatible τ z (choice p f N i) := by
  refine ⟨ht,neg,fun a => ?_⟩
  unfold choice
  congr 1
  funext t
  rw [profile,profile,probe_even ht,f.even]

theorem centered (p : ℕ) (ht : Function.Involutive τ) (f : Signal τ) (N : ℝ)
    (i : E × Bool) (t : ℝ) :
    ∑ a, profile p f N i a t = (Fintype.card E : ℝ) * t := by
  simp only [profile,sum_add_distrib, ← sum_mul, ← sum_div, ← mul_sum,
    probe_sum ht, f.zero, zero_div, mul_zero, zero_mul, sum_const,card_univ,nsmul_eq_mul,add_zero]

def scale (K N : ℝ) := K + 32*N

theorem scale_nonneg {K : ℝ} (k : 0 ≤ K) (n : 0 ≤ N) : 0 ≤ scale K N := by
  unfold scale
  positivity

theorem ready {K : ℝ}
    (large : (2 * scale K N)^2 ≤ width p) :
    eps p * scale K N ≤ 1/2 := by
  have mp : 0 < (mesh p : ℝ) := one_div_pos.mp (eps_pos p)
  have h : 2 * scale K N ≤ (mesh p : ℝ) :=
    le_of_sq_le_sq ((large.trans (mesh_bounds p).2)) mp.le
  rw [eps]
  field_simp
  linarith only [h]

theorem scaled_displacement (p : ℕ) [Fact p.Prime] {r v : ℝ} (hr : |r| ≤ N)
    {u : ℝ} (hu : |u| ≤ 32*v) :
    |(r/width p)*u| ≤ (32*N/width p)*v := by
  have d := wide p
  rw [abs_mul,abs_div,abs_of_pos d]
  refine (mul_le_mul (div_le_div_of_nonneg_right hr d.le) hu (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans hr) d.le)).trans ?_
  exact le_of_eq (by ring)

variable [Nonempty E]

theorem profile_lip (f : Signal τ) (n : 0 ≤ N) (i : E × Bool) (a : E) (u v : ℝ) :
    |profile p f N i a v - profile p f N i a u - (v-u)| ≤
      (eps p * scale f.K N) * |v-u| := by
  have e : profile p f N i a v - profile p f N i a u - (v-u) =
      eps p * (f.G a v - f.G a u) +
        (probe τ N i a/width p) * (control v - control u) := by unfold profile; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (eps_pos p)]
  have h := scaled_displacement p (probe_bound τ n i a) (control_lip u v)
  have h' : 32*N/width p ≤ 32*N*eps p := by
    simpa only [← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (width_inv p) (show 0 ≤ 32*N by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left (f.lip a u v) (eps_pos p).le)
    (h.trans (mul_le_mul_of_nonneg_right h' (abs_nonneg _)))).trans ?_
  exact le_of_eq (by unfold scale; ring)

theorem balance (ht : Function.Involutive τ) (f : Signal τ) (n : 0 ≤ N)
    (hp : eps p * scale f.K N ≤ 1/2) (i : E × Bool) :
    Balanced (profile p f N i) (choice p f N i) := by
  refine ⟨fun a => quant_pair _ ?_ ?_ ?_, fun t _ _ => centered p ht f N i t⟩
  · simp only [profile,(f.ends a).1,control_ends.1,mul_zero,add_zero]
  · simp only [profile,(f.ends a).2,control_ends.2,mul_zero,add_zero]
  · intro u v _ le _
    have h := (profile_lip (p := p) f n i a u v).trans
      (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr le), abs_le] at h
    constructor <;> linarith only [le,h.1,h.2]

end LatinCalibration
end
