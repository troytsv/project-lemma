module

public import Lemma039.LatinGrowthArray
public import Lemma039.LatinGrowthStep

@[expose] public section

open LatinPhase LatinCalibration
noncomputable section
namespace LatinGrowth

variable (E : Type) [Fintype E] [Nonempty E] {m p : ℕ}
  [NeZero m] [Fact p.Prime]

omit [NeZero m] in
theorem profile_price (hm : 2 ≤ m) (hp : 5 ≤ p) (small : m^96 ≤ p)
    (hc : Fintype.card E ≤ 2*m^2) :
    0 ≤ eps p*lipK E ∧ eps p*lipK E ≤ 256/(m:ℝ)^43 ∧ 256/(m:ℝ)^43 ≤ 1 := by
  have mp : 0 < m := by omega
  have x : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have b := (range_bounds hm hp small).2
  have pos := eps_pos p
  have rootP := root_pos E
  have k0 : 0 ≤ lipK E := by unfold lipK; positivity
  have ms : (0:ℝ) < mesh p := one_div_pos.mp pos
  have r : (m:ℝ)^48 ≤ 2*(mesh p:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,mul_pow]
    have v := (mesh_bounds p).2
    change (m:ℝ)^96 ≤ _
    linarith only [b,v,wide p]
  refine ⟨mul_nonneg pos.le k0,?_,?_⟩
  · rw [eps,one_div,mul_comm,← div_eq_mul_inv,
      div_le_div_iff₀ ms (by positivity : (0:ℝ) < (m:ℝ)^43)]
    calc
      _ ≤ (2^7*(m:ℝ)^5) * (m:ℝ)^43 :=
        mul_le_mul_of_nonneg_right (coefficient_inputs E m hc).1 (by positivity)
      _ = 2^7*(m:ℝ)^48 := by ring
      _ ≤ _ := by linarith only [r]
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^43),one_mul]
    have x2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    exact le_trans (by norm_num : (256:ℝ) ≤ 2^8)
      ((pow_le_pow_left₀ (by norm_num) x2 8).trans (pow_le_pow_right₀ x (by decide)))

omit [NeZero m] in
theorem pad_bound (hm : 2 ≤ m) (hc : Fintype.card E ≤ 2*m^2) :
    LatinRef.pad E (marginN E) ≤ 2000*(m:ℝ)^4 := by
  have x : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have c : (Fintype.card E:ℝ) ≤ 2*(m:ℝ)^2 := by exact_mod_cast hc
  have v : 3+32*marginN E ≤ 1000*(m:ℝ)^2 := by
    linarith only [(coefficient_inputs E m hc).2,one_le_pow₀ (n:=2) x]
  have hn := margin_pos E
  exact (mul_le_mul c v (by positivity) (by positivity)).trans_eq (by ring)

theorem old_window (hm : 2 ≤ m) (hp : 5 ≤ p) (small : m^96 ≤ p)
    (hb : B m < Fintype.card E) (hc : Fintype.card E ≤ 2*m^2) :
    0 ≤ slope m p E ∧ slope m p E ≤ 2 ∧ 0 ≤ slack m p E ∧
      slack m p E + slope m p E ≤ (step p:ℝ) := by
  have mp : 0 < m := by omega
  have x : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨k0,e,u⟩ := profile_price E hm hp small hc
  have c : 0 < (Fintype.card E:ℝ) := by exact_mod_cast Fintype.card_pos
  have s0 : 0 ≤ slope m p E := by
    unfold slope LatinRef.rate LatinRef.slope
    exact mul_nonneg (by positivity) (by linarith only [k0])
  have ss : slope m p E ≤ 2 := by
    have l : (B m : ℝ) / Fintype.card E ≤ 1 :=
      (div_le_one c).mpr (by exact_mod_cast hb.le)
    unfold slope LatinRef.rate LatinRef.slope
    refine (mul_le_of_le_one_left (by linarith only [k0]) l).trans ?_
    linarith only [e,u]
  have pad := LatinRef.pad_nonneg E (margin_pos E).le
  have product := mul_le_mul ss (pad_bound E hm hc) pad (by norm_num)
  have Bupper : (B m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast primitive_le m
  refine ⟨s0,ss,by unfold slack; positivity,?_⟩
  have h1 : slack m p E + slope m p E ≤ 2^13*(m:ℝ)^4 := by
    unfold slack
    linarith only [Bupper,ss,product,one_le_pow₀ (n:=4) x,pow_le_pow_right₀ x (by decide : 2 ≤ 4)]
  have p48 : (m:ℝ)^48 ≤ Real.sqrt p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,Real.sq_sqrt (by positivity : (0:ℝ) ≤ p)]
    exact_mod_cast small
  have q := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ m by exact_mod_cast hm) 13
  refine h1.trans ((mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ (m:ℝ)^4)).trans ?_)
  rw [← pow_add]
  exact (pow_le_pow_right₀ x (by decide : 13+4 ≤ 48)).trans (p48.trans
    ((le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_trans (by norm_num) (LatinDisc.levels_ge p))).trans
      (step_size hp).1))

end LatinGrowth
end
