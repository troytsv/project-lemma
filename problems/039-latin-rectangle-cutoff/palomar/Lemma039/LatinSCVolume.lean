module

public import Lemma039.LatinSCPrice
public import Lemma039.LatinSCCollision

@[expose] public section

open Finset LatinPhase LatinCalibration LatinBetween
noncomputable section
namespace LatinStrict

/-- Integer rounding is used here. Real m² ≤ 3C alone would not give m ≤ C. -/
private theorem modulus {m C : ℕ} (h : (m:ℝ)^2 ≤ 3*C) : m ≤ C := by
  have t : m^2 ≤ 3*C := by exact_mod_cast h
  by_cases b : m < 3
  · interval_cases m <;> norm_num at t ⊢ <;> omega
  · have e : 3*m ≤ m^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

private theorem price_ratio {M P J : ℝ} (hP : 0 ≤ P) (j : 0 < J)
    (hM : M ≤ J^2) (j3 : J^3 ≤ Real.sqrt P) :
    M*(P*(2*(2048*Real.sqrt P/J)^2 + 2*J^2*(2048*Real.sqrt P/J))) ≤ 8400000*P^2 := by
  have mj : M*J ≤ Real.sqrt P := (mul_le_mul_of_nonneg_right hM j.le).trans
    (by rw [← pow_succ]; exact j3)
  have mm : M/J^2 ≤ 1 := (div_le_one (by positivity)).mpr hM
  calc
    _ = 8388608 * P * Real.sqrt P ^ 2 * (M/J^2) + 4096 * P * Real.sqrt P * (M*J) := by
      field_simp
      ring
    _ ≤ 8388608 * P * Real.sqrt P ^ 2 * 1 + 4096 * P * Real.sqrt P * Real.sqrt P :=
      add_le_add (mul_le_mul_of_nonneg_left mm (by positivity))
        (mul_le_mul_of_nonneg_left mj (by positivity))
    _ ≤ _ := by
      rw [mul_assoc (4096*P), ← sq, Real.sq_sqrt hP]
      linarith only [sq_nonneg P]

structure Sizes (E : Type*) [Fintype E] (m p : ℕ) : Prop where
  prime_size : 7 ≤ p
  smaller : m < p
  fits : root E^2 ≤ (p:ℝ)
  primitive : (m:ℝ)^2 ≤ 3*(Fintype.card E:ℝ)
  thin_rate : (m:ℝ)*(Fintype.card E:ℝ)^2 ≤ p
  local_rate : (m:ℝ)*budget E p ≤ 8400000*(p:ℝ)^2
  separate : delta E p < 1/(m:ℝ)

variable {E : Type*} [Fintype E] [Nonempty E] {p m : ℕ} [Fact p.Prime] [NeZero m]

theorem sizes (large : cutoff E ≤ width p) (hc : B m ≤ Fintype.card E) : Sizes E m p := by
  have primitive : (m:ℝ)^2 ≤ 3*(Fintype.card E:ℝ) := (b_density m (NeZero.pos m)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))
  have mC : (m:ℝ) ≤ Fintype.card E := by exact_mod_cast modulus primitive
  have mJ := mC.trans (root_fits E)
  have J := root_pos E
  have c1 : 1 ≤ (Fintype.card E:ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  have j1 : 1 ≤ root E := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg p
  have cap : 2*scale (lipK E) (marginN E) ≤ Real.sqrt p :=
    le_of_sq_le_sq (large.trans (by unfold width; linarith only [Real.sq_sqrt h0]))
      (Real.sqrt_nonneg _)
  rw [LatinCalibration.scale,lipK,marginN] at cap
  have j3 : 16*root E^3 ≤ Real.sqrt p := by
    linarith only [cap,c1,mul_le_mul_of_nonneg_right c1 (pow_nonneg J.le 3)]
  have j6 : (16*root E^3)^2 ≤ (p:ℝ) :=
    (pow_le_pow_left₀ (by positivity) j3 2).trans_eq (Real.sq_sqrt h0)
  have j26 : root E^2 < (p:ℝ) := by
    linarith only [j6,pow_le_pow_right₀ j1 (show 2≤6 by decide),show 1 ≤ root E ^ 6 from one_le_pow₀ j1]
  refine ⟨?_,by exact_mod_cast mJ.trans_lt j26,j26.le,primitive,?_,?_,?_⟩
  · have h : (7:ℝ) ≤ p := by linarith only [j6,show 1 ≤ root E ^ 6 from one_le_pow₀ j1]
    exact_mod_cast h
  · calc
      _ ≤ root E^2 * (root E^2)^2 :=
        mul_le_mul mJ (pow_le_pow_left₀ (Nat.cast_nonneg _) (root_fits E) 2)
          (by positivity) (by positivity)
      _ ≤ _ := by linarith only [j6,show 1 ≤ root E ^ 6 from one_le_pow₀ j1]
  · exact price_ratio h0 J mJ (by linarith only [j3,pow_nonneg J.le 3])
  · refine (profiles large).2.trans_lt ?_
    have mp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
    exact one_div_lt_one_div_of_lt mp (by linarith only [mJ,mp])

end LatinStrict
end
