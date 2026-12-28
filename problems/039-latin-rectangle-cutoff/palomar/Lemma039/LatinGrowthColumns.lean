module

public import Lemma039.LatinGrowthPrefix

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinGrowth

def varianceScale (n : ℕ) := ⌈Real.sqrt n⌉₊

theorem variance_size {n : ℕ} (hn : 0 < n) :
    n ≤ varianceScale n ^ 2 ∧ varianceScale n ^ 2 ≤ 4*n := by
  have lo : 1 ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have up : (varianceScale n:ℝ) ≤ 2*Real.sqrt n := by
    unfold varianceScale
    linarith only [lo,Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ))]
  have low := pow_le_pow_left₀ (Real.sqrt_nonneg (n:ℝ)) (Nat.le_ceil _) 2
  have high := pow_le_pow_left₀ (Nat.cast_nonneg _) up 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at low
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at high
  norm_num at high
  unfold varianceScale at *
  exact_mod_cast And.intro low high

/-- Only numerical conditions for a future column repair are recorded.
    The window transfer itself needs a common deletion. -/
structure ColumnInput (m p k N n q : ℕ) (E : Type) [Fintype E] : Prop where
  exponent : 16*k*(N+1) ≤ 2^indexBound p
  prefix_le : prefixPrice p (N-n) ≤ 12*step p
  density : (q:ℝ)*scaled m p N n E ≤ (q:ℝ)-1
  allowance : 3*slackAfter m p N n E ≤ 131072*(q:ℝ)*step p
  q_two : 2 ≤ q
  h_pos : 0 < step p
  room : 4*LatinGrid.width q (step p) ≤ n
  chances : n ≤ 2^(6*step p-1)
  variance : k ≤ varianceScale n ^ 2 ∧ varianceScale n ^ 2 ≤ 4*n
  v_le : vPrice p n q ≤ vCoeff q * loss m p
  cost : (LatinRepair.cost k n (varianceScale n) (LatinGrid.width q (step p)):ℝ)/(n:ℝ)^3 ≤
    172*vCoeff q*loss m p

private theorem cost_control {m p k n q : ℕ} (np : 0 < n) (kn : k ≤ n)
    (v : vPrice p n q ≤ vCoeff q * loss m p)
    (room : vCoeff q*loss m p ≤ 1/4) :
    (LatinRepair.cost k n (varianceScale n) (LatinGrid.width q (step p)):ℝ)/(n:ℝ)^3 ≤
      172*vCoeff q*loss m p := by
  have h : 0 ≤ vPrice p n q := by unfold vPrice; positivity
  have b : (LatinGrid.width q (step p):ℝ)^2 ≤ vPrice p n q ^ 2*n := by
    rw [vPrice,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have sq : vPrice p n q ^ 2 ≤ vPrice p n q := by
    rw [sq]
    exact mul_le_of_le_one_right h (by linarith only [v,room])
  have z := LatinRepair.tolerance kn np (variance_size np).2 h b
  exact z.trans (by linarith only [v,sq])

theorem inputs (E : Type) [Fintype E] [Nonempty E] {m p n N q : ℕ}
    [NeZero m] [Fact p.Prime] {a : ℝ} (hm : 2 ≤ m) (hp : 5 ≤ p) (small : m^96 ≤ p)
    (ha : 1/2 ≤ a) (ha' : a < 1) (hb : B m < Fintype.card E) (hc : Fintype.card E ≤ 2*m^2)
    (hN : N = full (Fintype.card E) p) (v : Sizes a m p (height m p) N)
    (hn : forCeil (height m p) a ≤ n) (hn' : n ≤ forFloor (height m p) a)
    (space : Room a (loss m p) q) :
    ColumnInput m p (height m p) N n q E := by
  have q2 := space.q_two
  have kn := v.le.trans hn
  have nN := hn'.trans v.full_le
  have np := v.k_pos.trans_le kn
  have exp := prefix_exponent hm hp small (kn.trans nN) v.old
  have s : N-n ≤ p := by
    have hd := v.drop.trans (Nat.add_le_add_right hn (half p))
    unfold half at hd
    omega
  have pfx := prefix_price hp s
  have den := (after_rounding E hm hp small ha ha' hc hN v hn hn').2.2
  have gap := (mul_le_mul_of_nonneg_left den (Nat.cast_nonneg q)).trans space.gap
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have short : scaled m p N n E ≤ 1 := by
    apply le_of_mul_le_mul_left _ qp
    linarith only [gap]
  have sl := (old_window E hm hp small hb hc).2.2.2
  have n8 := v.high.trans (Nat.mul_le_mul_left 8 kn)
  obtain ⟨pow,c⟩ := step_scale q hm hp small n8 (nN.trans v.old)
  have h : 0 < step p := Nat.pos_of_ne_zero fun hz => by rw [hz] at pow; simp at pow; omega
  have vsmall : vPrice p n q ≤ vCoeff q * loss m p := by
    refine c.trans ?_
    rw [vCoeff,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (loss_dominates hm p).2 (by positivity)
  refine ⟨exp,pfx,gap,?_,q2,h,spare np (vsmall.trans space.tiny),LatinRepair.power_budget h pow,
    ⟨kn.trans (variance_size np).1,(variance_size np).2⟩,vsmall,cost_control np kn vsmall space.tiny⟩
  have bound := mul_le_mul_of_nonneg_right short
    (Nat.cast_nonneg (α := ℝ) (prefixPrice p (N-n)))
  have pfx' : (prefixPrice p (N-n):ℝ) ≤ 12*step p := by exact_mod_cast pfx
  have qh := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ q by exact_mod_cast q2)
    (Nat.cast_nonneg (α := ℝ) (step p))
  unfold slackAfter
  linarith only [sl,bound,pfx',qh,Nat.cast_nonneg (α:=ℝ) (step p)]

end LatinGrowth
end
