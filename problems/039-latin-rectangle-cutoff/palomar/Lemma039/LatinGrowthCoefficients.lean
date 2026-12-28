module

public import Lemma039.LatinLawDecay
public import Lemma039.LatinOrderedCells

@[expose] public section

open LatinCalibration
namespace LatinGrowth

/-- The class count includes every copy, even when two phases coincide. -/
theorem coefficient_inputs (E : Type) [Fintype E] [Nonempty E] (m : ℕ)
    (hc : Fintype.card E ≤ 2*m^2) :
    lipK E ≤ 2^7 * (m:ℝ)^5 ∧ marginN E ≤ 30 * (m:ℝ)^2 := by
  have C : (Fintype.card E : ℝ) ≤ 2 * (m:ℝ)^2 := by exact_mod_cast hc
  have lt : Fintype.card E - 1 < (2*m)^2 := by
    have := Fintype.card_pos (α := E)
    rw [show (2*m)^2 = 4*m^2 by ring]
    omega
  have hs : Nat.sqrt (Fintype.card E - 1) + 1 ≤ 2*m := by
    apply Nat.succ_le_of_lt
    by_contra! h
    exact (not_le.mpr lt) ((Nat.pow_le_pow_left h 2).trans (Nat.sqrt_le' _))
  have hr : LatinCalibration.root E ≤ 2*(m:ℝ) := by
    unfold LatinCalibration.root
    exact_mod_cast hs
  constructor
  · have r := root_pos E
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le hr 3)
      (by norm_num : (0:ℝ) ≤ 8)
    unfold lipK
    exact (mul_le_mul C h (by positivity) (by positivity)).trans_eq (by ring)
  · unfold marginN
    linarith only [C]

private theorem cost_upper (E : Type) [Fintype E] [Nonempty E] {x : ℝ}
    (hx : 1 ≤ x) (hk : 0 ≤ lipK E) (k : lipK E ≤ 2^7*x^5)
    (n : marginN E ≤ 30*x^2) (s : scale (lipK E) (marginN E) ≤ 2^11*x^5) :
    LatinLaw.cost E ≤ 2^24*x^7 := by
  have a : allowance (marginN E) ≤ 2^10*x^2 := by
    unfold allowance
    linarith only [n,one_le_pow₀ (n := 2) hx]
  have b : 2*lipK E + allowance (marginN E) ≤ 2^11*x^5 := by
    linarith only [k,a,pow_le_pow_right₀ hx (by decide : 2 ≤ 5),sq_nonneg x]
  have b0 := add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk)
    (allowance_nonneg (margin_pos E).le)
  have prod : crossPrice (lipK E) (marginN E) ≤ 2^21*x^7 :=
    (mul_le_mul a b b0 (by positivity)).trans_eq (by ring)
  unfold LatinLaw.cost totalPrice
  linarith only [prod,s,pow_le_pow_right₀ hx (by decide : 5 ≤ 7),one_le_pow₀ (n := 7) hx]

private theorem profile_upper (E : Type) [Fintype E] [Nonempty E] {x : ℝ}
    (hx : 1 ≤ x) (hk : 0 ≤ lipK E) (k : lipK E ≤ 2^7*x^5)
    (n : marginN E ≤ 30*x^2) (s : scale (lipK E) (marginN E) ≤ 2^11*x^5) :
    LatinLaw.bound E ≤ 2^19*x^10 := by
  have hx0 := zero_lt_one.trans_le hx
  have prod : lipK E * scale (lipK E) (marginN E) ≤ 2^18*x^10 :=
    (mul_le_mul k s (scale_nonneg hk (margin_pos E).le) (by positivity)).trans_eq (by ring)
  have h10 := one_le_pow₀ (n := 10) hx
  unfold LatinLaw.bound
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [h10]
  · linarith only [k,pow_le_pow_right₀ hx (by decide : 5 ≤ 10),h10]
  · unfold midPrice
    linarith only [prod,n,pow_le_pow_right₀ hx (by decide : 2 ≤ 10),h10]

/-- Explicit envelopes for all four coefficients at the growing modulus. -/
theorem coefficients (E : Type) [Fintype E] [Nonempty E] (m : ℕ) (hm : 2 ≤ m)
    (hc : Fintype.card E ≤ 2*m^2) (hb : LatinPhase.B m ≤ m^2) :
    LatinCalibration.cutoff E ≤ 2^24*(m:ℝ)^10 ∧
    LatinLaw.factor E m ≤ 2^24*(m:ℝ)^9 ∧
    LatinLaw.bound E ≤ 2^19*(m:ℝ)^10 ∧
    LatinOrdered.drift E ≤ 2^20*(m:ℝ)^12 := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨k,n⟩ := coefficient_inputs E m hc
  have hk : 0 ≤ lipK E := by
    have := root_pos E
    unfold lipK
    positivity
  have s : scale (lipK E) (marginN E) ≤ 2^11*(m:ℝ)^5 := by
    unfold scale
    linarith only [k,n,pow_le_pow_right₀ h1 (by decide : 2 ≤ 5),sq_nonneg (m:ℝ)]
  have u := profile_upper E h1 hk k n s
  refine ⟨?_,?_,u,?_⟩
  · have h2 := mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2)
    have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (scale_nonneg hk (margin_pos E).le)
    unfold cutoff
    exact (pow_le_pow_left₀ h0 h2 2).trans_eq (by ring)
  · have b : (LatinPhase.B m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hb
    have prod : (LatinPhase.B m:ℝ) * LatinLaw.cost E ≤ 2^24*(m:ℝ)^9 :=
      (mul_le_mul b (cost_upper E h1 hk k n s) (LatinLaw.cost_nonneg E)
        (sq_nonneg (m:ℝ))).trans_eq (by ring)
    unfold LatinLaw.factor
    rw [mul_add,div_mul_eq_mul_div]
    linarith only [prod,b,pow_le_pow_right₀ h1 (by decide : 2 ≤ 9),sq_nonneg (m:ℝ)]
  · have C : (Fintype.card E:ℝ) ≤ 2*(m:ℝ)^2 := by exact_mod_cast hc
    have rad : LatinOrdered.radius E ≤ 2^19*(m:ℝ)^10 := (LatinLaw.bound_price E).trans u
    have prod : (Fintype.card E:ℝ) * LatinOrdered.radius E ≤ 2^20*(m:ℝ)^12 := by
      rw [mul_comm (Fintype.card E:ℝ)]
      exact (mul_le_mul rad C (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    unfold LatinOrdered.drift
    linarith only [prod,C,pow_le_pow_right₀ h1 (by decide : 2 ≤ 12),sq_nonneg (m:ℝ)]

end LatinGrowth
