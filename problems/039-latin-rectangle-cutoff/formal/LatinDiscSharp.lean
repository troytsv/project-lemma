import LatinDiscReal

open Finset
noncomputable section
namespace LatinDisc.Hostile
variable {p : ℕ} [Fact p.Prime]

def quadratic (p : ℕ) [Fact p.Prime] (s : ZMod p) : ℂ := chi p (s*s)

theorem quadratic_unit (s : ZMod p) : ‖quadratic p s‖ = 1 := chi_norm (s*s)

private theorem shifted (a : ZMod p) :
    hat (quadratic p) (a+a) = hat (quadratic p) 0 * chi p (-(a*a)) := by
  have factor (s : ZMod p) :
      quadratic p (s+a) * chi p (-((a+a)*(s+a))) = quadratic p s * chi p (-(a*a)) := by
    unfold quadratic
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have tr := Equiv.sum_comp (Equiv.addRight a)
    (fun s => quadratic p s * chi p (-((a+a)*s)))
  change (∑ s, quadratic p (s+a) * chi p (-((a+a)*(s+a)))) = _ at tr
  rw [hat, ← tr, hat, div_mul_eq_mul_div, sum_mul]
  simp only [factor, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]

private theorem flat (hp : 3 ≤ p) (i : ZMod p) :
    ‖hat (quadratic p) i‖ = ‖hat (quadratic p) 0‖ := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have e : (1 : ZMod p) = -1 := by
      rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two]
      exact he
    have := ZMod.neg_one_eq_one_iff.mp e.symm
    omega
  have h := shifted (i/2)
  rw [← mul_two, div_mul_cancel₀ _ h2] at h
  rw [h, norm_mul, chi_norm, mul_one]

theorem quadratic_hat (hp : 3 ≤ p) (i : ZMod p) :
    ‖hat (quadratic p) i‖ = 1 / Real.sqrt p := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : ‖hat (quadratic p) 0‖ ^ 2 = 1 / (p : ℝ) := by
    rw [eq_div_iff hpos.ne', mul_comm]
    calc
      _ = ∑ _j : ZMod p, ‖hat (quadratic p) 0‖ ^ 2 := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ j : ZMod p, ‖hat (quadratic p) j‖ ^ 2 := by
        apply sum_congr rfl
        intro j _
        rw [flat hp j]
      _ = 1 := by
        rw [parseval]
        simp only [quadratic_unit, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
          mul_one, div_self hpos.ne']
  rw [flat hp i, ← Real.sqrt_sq (norm_nonneg (hat (quadratic p) 0)), hs,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem slope_exact (hp : 3 ≤ p) (r : ZMod p) :
    ‖err r (fun s t => quadratic p s * mode 0 1 s t)‖ = 1 / Real.sqrt p := by
  rw [first_mode r 0 1 (quadratic p), ite_eq_right one_ne_zero, quadratic_hat hp]

theorem mean_exact (hp : 3 ≤ p) (R : Finset (ZMod p)) (hR : R.Nonempty) :
    meanErr R (fun s t => quadratic p s * mode 0 1 s t) = 1 / Real.sqrt p := by
  have hn : (0 : ℝ) < R.card := by exact_mod_cast card_pos.mpr hR
  change packet R (fun s t => quadratic p s * mode 0 1 s t) / (R.card:ℝ) = _
  rw [packet, sum_congr rfl (fun r _ => slope_exact hp r), sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']

/- The square-root loss also occurs for real weights against a real cosine.
   Both signs of the frequency contribute the same complex coefficient. -/
def wave (p : ℕ) [Fact p.Prime] (_s t : ZMod p) : ℝ := (chi p t).re

private theorem two_wave (p : ℕ) [Fact p.Prime] :
    (fun s t => (2:ℂ) * (wave p s t : ℂ)) =
    (fun s t : ZMod p => mode 0 1 s t + mode 0 (-1) s t) := by
  funext s t
  simp only [wave, mode, zero_mul, zero_add, one_mul, neg_one_mul, ← chi_conj]
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem wave_mass (p : ℕ) [Fact p.Prime] : rMass (wave p) ≤ 1 := by
  have h := mass_add (mode (0 : ZMod p) 1) (mode 0 (-1))
  rw [← two_wave p, mass_scale (2:ℂ) (fun s t => (wave p s t : ℂ)), Complex.norm_ofNat,
    mass_atom, mass_atom] at h
  unfold rMass
  linarith only [h]

private theorem even_hat (r : ZMod p) :
    hat (quadratic p) (-r) = hat (quadratic p) r := by
  have tr := Equiv.sum_comp (Equiv.neg (ZMod p))
    (fun s => quadratic p s * chi p (-(r*s)))
  change (∑ s, quadratic p (-s) * chi p (-(r*(-s)))) = _ at tr
  rw [hat, hat, ← tr]
  simp only [quadratic, neg_mul, mul_neg, neg_neg]

private theorem err_add (r : ZMod p) (f g : ZMod p → ZMod p → ℂ) :
    err r (fun s t => f s t + g s t) = err r f + err r g := by
  simp only [err, sum_add_distrib, add_div]
  ring

private theorem wave_exact (hp : 3 ≤ p) (r : ZMod p) :
    ‖err r (fun s t => quadratic p s * (wave p s t : ℂ))‖ = 1 / Real.sqrt p := by
  have e : (fun s t => (2:ℂ) * (quadratic p s * (wave p s t : ℂ))) =
      (fun s t => quadratic p s * mode 0 1 s t + quadratic p s * mode 0 (-1) s t) := by
    funext s t
    have hw := congrFun (congrFun (two_wave p) s) t
    change (2:ℂ) * (wave p s t : ℂ) = mode 0 1 s t + mode 0 (-1) s t at hw
    rw [mul_left_comm, hw, mul_add]
  have h := congrArg (err r) e
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  rw [err_scale r 2 (fun s t => quadratic p s * (wave p s t : ℂ)),
    err_add r (fun s t => quadratic p s * mode 0 1 s t)
      (fun s t => quadratic p s * mode 0 (-1) s t),
    first_mode r 0 1 (quadratic p), first_mode r 0 (-1) (quadratic p),
    ite_eq_right h1, ite_eq_right (neg_ne_zero.mpr h1),
    mul_one, mul_neg_one, zero_add, zero_add, neg_neg, even_hat, ← two_mul] at h
  rw [mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h, quadratic_hat hp]

theorem real_lower (hp : 3 ≤ p) (R : Finset (ZMod p)) (hR : R.Nonempty) :
    rMass (wave p) ≤ 1 ∧ ∃ z : ZMod p → ℝ, (∀ s, |z s| ≤ 1) ∧
      1 / Real.sqrt p / 2 ≤ total R (fun s t => z s * wave p s t) / (R.card : ℝ) := by
  let x := fun s => (quadratic p s).re
  let y := fun s => (quadratic p s).im
  let f := fun s t => x s * wave p s t
  let g := fun s t => y s * wave p s t
  have e : (fun s t => quadratic p s * (wave p s t : ℂ)) =
      (fun s t => (f s t : ℂ) + Complex.I * (g s t : ℂ)) := by
    funext s t
    dsimp only [f, g, x, y]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← mul_assoc, mul_comm Complex.I,
      ← add_mul, Complex.re_add_im]
  have h : (R.card : ℝ) * (1 / Real.sqrt p) ≤ total R f + total R g := by
    rw [total_eq R f, total_eq R g, packet, packet, ← sum_add_distrib]
    calc
      _ = ∑ _r ∈ R, 1 / Real.sqrt p := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro r _
        rw [← wave_exact hp r, e,
          err_add r (fun s t => (f s t : ℂ)) (fun s t => Complex.I * (g s t : ℂ)),
          err_scale r Complex.I (fun s t => (g s t : ℂ))]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_I, one_mul]
  have pick (t : ℝ) (ht : total R f + total R g ≤ t+t) :
      1 / Real.sqrt p / 2 ≤ t / (R.card : ℝ) := by
    have hn : (0 : ℝ) < R.card := by exact_mod_cast card_pos.mpr hR
    rw [le_div_iff₀ hn, mul_comm _ (R.card:ℝ), ← mul_div_assoc,
      div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_two]
    exact h.trans ht
  refine ⟨wave_mass p, ?_⟩
  rcases le_total (total R f) (total R g) with hfg | hgf
  · refine ⟨y, ?_, pick (total R g) (add_le_add hfg le_rfl)⟩
    exact fun s => (Complex.abs_im_le_norm (quadratic p s)).trans_eq (quadratic_unit s)
  · refine ⟨x, ?_, pick (total R f) (add_le_add le_rfl hgf)⟩
    exact fun s => (Complex.abs_re_le_norm (quadratic p s)).trans_eq (quadratic_unit s)

end LatinDisc.Hostile
