module

public import Lemma039.LatinTies
public import Lemma039.LatinHull

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]
  {τ : E → E} {z : E → H m} {g : E → ℝ → ℝ}

theorem wide (p : ℕ) [Fact p.Prime] : 0 < width p := width_pos (Fact.out : p.Prime).one_lt

def sMean (f : ZMod p → ℝ) := (∑ s ∈ LatinPhase.star p, f s) / width p

theorem sMean_const (p : ℕ) [Fact p.Prime] (u : ℝ) :
    sMean (p := p) (fun _ => u) = u := by
  rw [sMean, star_const, mul_div_cancel_left₀ _ (wide p).ne']

theorem sMean_neg (f : ZMod p → ℝ) : sMean (fun s => f (-s)) = sMean f := by
  simpa only [sMean, neg_one_mul] using congrArg (fun r : ℝ => r / width p)
    (sum_mul_star (neg_ne_zero.mpr one_ne_zero : (-1:ZMod p) ≠ 0) f)

def cost (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) :=
  sMean (p := p) (fun s => ell (mid z g b a s) - 1/3)

def err (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ) (a : E) :=
  rowMean m (fun b => cost p z g b a)

theorem err_even (p : ℕ) [Fact p.Prime] (h : Compatible τ z g) (a : E) :
    err p z g (τ a) = err p z g a := by
  apply rowMean_congr
  intro b _
  unfold cost
  rw [← sMean_neg (p := p) (fun s => ell (mid z g b (τ a) s) - 1/3)]
  simp only [h.mid_tau]

def full (E : Type*) [Fintype E] (p : ℕ) [Fact p.Prime] :=
  symbols E (LatinPhase.star p)

def entries (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (i : E × ZMod p) :=
  key z g b i.1 i.2

theorem full_size (E : Type*) [Fintype E] (p : ℕ) [Fact p.Prime] :
    ((full E p).card : ℝ) = Fintype.card E * width p := by
  rw [full,symbols,card_product,card_univ,card_star,Nat.cast_mul,width_nat]

omit [NeZero m] in
theorem actual_mid (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (i : E × ZMod p) :
    midpoint (full E p) (entries z g b) i = mid z g b i.1 i.2 := by
  rw [midpoint,full_size,full,symbols,sum_product]
  rfl

variable [Nonempty E]

theorem full_nonempty (E : Type*) [Fintype E] [Nonempty E] (p : ℕ) [Fact p.Prime] :
    (full E p).Nonempty := by
  have h : 0 < ((full E p).card : ℝ) := by
    rw [full_size]
    exact mul_pos (card_real_pos E) (wide p)
  exact card_pos.mp (by exact_mod_cast h)

omit [NeZero m] in
theorem mid_unit (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) (s : ZMod p) :
    0 ≤ mid z g b a s ∧ mid z g b a s ≤ 1 := by
  have h (i : E × ZMod p) :
      0 ≤ credit (entries z g b i) (key z g b a s) ∧
        credit (entries z g b i) (key z g b a s) ≤ 1 := by
    unfold credit
    split_ifs <;> norm_num
  change 0 ≤ mid z g b (a,s).1 (a,s).2 ∧ mid z g b (a,s).1 (a,s).2 ≤ 1
  rw [← actual_mid, midpoint]
  have pos : 0 < ((full E p).card : ℝ) := by
    rw [full_size]
    exact mul_pos (card_real_pos E) (wide p)
  refine ⟨div_nonneg (sum_nonneg (fun i _ => (h i).1)) pos.le,
    (div_le_iff₀ pos).mpr ?_⟩
  simpa only [entries,sum_const,nsmul_eq_mul,mul_one,one_mul] using
    sum_le_sum (s := full E p) (fun i _ => (h i).2)

omit [NeZero m] in
/-- Exact pooled error. The sum uses one term per label in the full pool,
    so each block of size t contributes t cubed to the numerator. -/
theorem pool_exact (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ) (b : H m) :
    (∑ a, cost p z g b a) / (Fintype.card E : ℝ) =
      -(∑ i ∈ full E p, (tieCount (full E p) (entries z g b) i : ℝ)^2) /
        (12 * ((full E p).card : ℝ)^3) := by
  have e := tie_exact _ (full_nonempty E p) (entries z g b)
  simp only [actual_mid] at e
  have u : (∑ a, cost p z g b a) / (Fintype.card E : ℝ) =
      (∑ i ∈ full E p, (mid z g b i.1 i.2 ^ 2 - mid z g b i.1 i.2 + 1/2 - 1/3)) /
        ((full E p).card : ℝ) := by
    rw [full_size,full,symbols,sum_product]
    simp only [cost,sMean,ell,← sum_div,div_div,mul_comm (width p)]
  rw [u,e,div_div]
  ring

omit [NeZero m] in
theorem pool_bound (z : E → H m) (g : E → ℝ → ℝ) (b : H m)
    (ties : ∀ i ∈ full E p, (tieCount (full E p) (entries z g b) i : ℝ) ≤
      2 * (Fintype.card E : ℝ)) :
    |(∑ a, cost p z g b a) / (Fintype.card E : ℝ)| ≤ 1 / (3 * width p ^ 2) := by
  have d := wide p
  have r := card_real_pos E
  have pos : 0 < ((full E p).card : ℝ) := by rw [full_size]; exact mul_pos r d
  rw [pool_exact,abs_div,abs_neg,abs_of_nonneg (by positivity),
    abs_of_pos (by positivity)]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (s := full E p) (fun i hi => pow_le_pow_left₀ (Nat.cast_nonneg _) (ties i hi) 2))
      (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,full_size]
  exact le_of_eq (by field_simp; ring)

theorem pooled (z : E → H m) (g : E → ℝ → ℝ)
    (ties : ∀ b ∈ L m, ∀ i ∈ full E p, (tieCount (full E p) (entries z g b) i : ℝ) ≤
      2 * (Fintype.card E : ℝ)) :
    |(∑ a, err p z g a) / (Fintype.card E : ℝ)| ≤ 1 / (3 * width p ^ 2) := by
  have e : ∑ a, err p z g a = rowMean m (fun b => ∑ a, cost p z g b a) := by
    simp only [err,rowMean,← sum_div]
    rw [sum_comm]
  rw [e,← rowMean_div]
  exact rowMean_abs fun b hb => pool_bound z g b (ties b hb)

end LatinCalibration
end
