module

public import Lemma039.EulerDensity
public import Lemma039.Rounding

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinSelect

private theorem price_slack {x y a ε : ℝ} (ha : 1/2 ≤ a) (he : 0 < ε)
    (hx : x < cutoff + ε/20) (hy : y < ε/20) :
    5/3*(x/a - 1 + y) < 5/(3*a)*(cutoff-a) + ε/2 := by
  have ha' : 0 < a := by linarith
  have h : (x-cutoff)/a < ε/10 := by
    apply (div_lt_iff₀ ha').mpr
    linarith only [hx, mul_le_mul_of_nonneg_left ha he.le]
  rw [sub_div] at h
  rw [show 5/(3*a)*(cutoff-a) = 5/3 * (cutoff/a-1) by field_simp]
  linarith only [h,hy,he]

/-- The modulus works simultaneously for the ordinary ceiling and for
the strict, one-sided choice floor+1. No input about Latin repair. -/
theorem window {a ε : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ cutoff)
    (he : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ N ≤ m ∧
      ∀ C : ℕ, (B m:ℝ)/a ≤ C → (C:ℝ) ≤ (B m:ℝ)/a + 1 →
        m^2 < C ∧ C ≤ 2*m^2 ∧ a-ε < (B m:ℝ)/C ∧ (B m:ℝ)/C ≤ a ∧
        5 * (B m:ℝ) * ((C-m^2:ℕ):ℝ) / (3 * (C:ℝ)^2) < 5/(3*a)*(cutoff-a) + ε/2 := by
  have hd : 0 < ε/20 := by positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(ε/20))
  obtain ⟨m,hm,hM,_,hb,hlo,hhi⟩ := select_modulus 1 (by decide) (max N L) _ hd
  have hm' : 0 < m := by omega
  have hr : 0 < m^2 := by positivity
  have hr' : (0:ℝ) < ((m^2:ℕ):ℝ) := by positivity
  have hsmall : 1 / ((m^2:ℕ):ℝ) < ε/20 := by
    rw [div_lt_iff₀ hr',mul_comm]
    apply (div_lt_iff₀ hd).mp
    have h : L ≤ m^2 := (le_max_right _ _).trans (hM.trans (by nlinarith))
    exact hL.trans_le (by exact_mod_cast h)
  have hB := (lt_div_iff₀ hr').mp (ha₀.trans_lt hlo)
  refine ⟨m,hm,(le_max_left _ _).trans hM,?_⟩
  intro C hc hc'
  obtain ⟨hrc,h2,hca,hgap,hcost⟩ := rounded_bounds hr ha hB hb hc hc'
  exact ⟨hrc,h2,by linarith only [hgap,hsmall,he],hca,
    hcost.trans_lt (price_slack ha he hhi hsmall)⟩

theorem choose_classes {a ε : ℝ} (ha : 1/2 ≤ a) (ha₀ : a ≤ cutoff)
    (he : 0 < ε) (N : ℕ) :
    ∃ m C : ℕ, 2 ≤ m ∧ N ≤ m ∧ C = ⌊(B m:ℝ)/a⌋₊ + 1 ∧
      m^2 < C ∧ C ≤ 2*m^2 ∧ a-ε < (B m:ℝ)/C ∧ (B m:ℝ)/C < a ∧
      5 * (B m:ℝ) * ((C-m^2:ℕ):ℝ) / (3 * (C:ℝ)^2) < 5/(3*a)*(cutoff-a) + ε/2 := by
  obtain ⟨m,hm,hM,hw⟩ := window ha ha₀ he N
  let C := ⌊(B m:ℝ)/a⌋₊ + 1
  have ha' : 0 < a := by linarith only [ha]
  have h₁ : (B m:ℝ)/a < C := by
    simp only [C,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h₂ : (C:ℝ) ≤ (B m:ℝ)/a + 1 := by
    simp only [C,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) ha'.le)) _
  obtain ⟨hrc,h2,hgap,_,hcost⟩ := hw C h₁.le h₂
  have hc : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
  refine ⟨m,C,hm,hM,rfl,hrc,h2,hgap,?_,hcost⟩
  rw [div_lt_iff₀ hc,mul_comm]
  exact (div_lt_iff₀ ha').mp h₁

end LatinSelect
end
