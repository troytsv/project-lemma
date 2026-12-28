module

public import Lemma039.SelectionSpec
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

open Filter Finset LatinPhase
open scoped Topology
noncomputable section
namespace LatinSelect

def density (n : ℕ) : ℝ :=
  ∏ p ∈ n.primesBelow, (1 - 1/(p:ℝ)^2)

private def reciprocalSquare : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ)^2
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [Nat.cast_mul, mul_pow, one_div, mul_inv]

/-- The full product, obtained by inverting after taking the limit.
    The term at 0 in the zeta sum is 0. -/
theorem tendsto_density : Tendsto density atTop (𝓝 cutoff) := by
  have hs : HasSum (fun n : ℕ => reciprocalSquare n) (Real.pi^2 / 6) := hasSum_zeta_two
  have h := EulerProduct.eulerProduct_completely_multiplicative
    (f := reciprocalSquare) hs.summable.norm
  rw [hs.tsum_eq] at h
  have hc := h.inv₀ (by positivity : (Real.pi^2 / 6) ≠ 0)
  simp only [prod_inv_distrib, inv_inv, inv_div] at hc
  exact hc

theorem density_pos (n : ℕ) : 0 < density n := by
  apply Finset.prod_pos
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
  have h' : (1:ℝ) < (p:ℝ)^2 := by nlinarith
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < (p:ℝ)^2)).mpr h')

private theorem density_step {p : ℕ} (hp : p.Prime) : density (p + 1) < density p := by
  have hpn : p ∉ p.primesBelow := by simp [Nat.mem_primesBelow]
  have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
  unfold density
  rw [Nat.primesBelow_succ, ite_eq_left hp, Finset.prod_insert hpn]
  exact mul_lt_of_lt_one_left (density_pos p) (sub_lt_self 1 (by positivity))

theorem density_anti : Antitone density := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases hp : n.Prime
  · exact (density_step hp).le
  · simp only [density, Nat.primesBelow_succ, ite_eq_right hp, le_refl]

theorem above_cutoff (n : ℕ) : cutoff < density n := by
  obtain ⟨p,hpn,hp⟩ := Nat.exists_infinite_primes n
  have h : cutoff ≤ density (p+1) := by
    apply le_of_tendsto tendsto_density
    exact (eventually_ge_atTop (p+1)).mono (fun _ hi => density_anti hi)
  exact h.trans_lt ((density_step hp).trans_le (density_anti hpn))

private theorem fac_support {p n : ℕ} (hp : p.Prime) (h : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero =>
    exact False.elim (hp.not_dvd_one h)
  | succ n ihn =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · exact Nat.le_of_dvd (Nat.succ_pos _) hd
    · exact Nat.le_succ_of_le (ihn hd)

theorem factorial_density (n : ℕ) :
    (B n.factorial : ℝ) / ((n.factorial ^ 2 : ℕ) : ℝ) = density (n+1) := by
  have hn := Nat.factorial_pos n
  have h : n.factorial.primeFactors = (n+1).primesBelow := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesBelow]
    exact ⟨fun ⟨hp,hp',_⟩ => ⟨Nat.lt_succ_of_le (fac_support hp hp'),hp⟩,
      fun ⟨hp,hprime⟩ => ⟨hprime,Nat.dvd_factorial hprime.pos (Nat.le_of_lt_succ hp),hn.ne'⟩⟩
  rw [Nat.cast_pow, B_product hn, h, mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-- Cofinal moduli with an arbitrary prescribed square divisor. Factorials
    have the same prime supports as the primorials and allow the divisor. -/
theorem select_modulus (u : ℕ) (hu : 0 < u) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, 2 ≤ m ∧ N ≤ m ∧ u^2 ∣ m ∧ B m < m^2 ∧
      cutoff < (B m : ℝ) / ((m^2 : ℕ) : ℝ) ∧
      (B m : ℝ) / ((m^2 : ℕ) : ℝ) < cutoff + ε := by
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (tendsto_density.eventually (gt_mem_nhds (lt_add_of_pos_right cutoff he)))
  let t := max (max 2 N) (max (u^2) L)
  have ht : 2 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have hNt : N ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have hut : u^2 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have hLt : L ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have htm := Nat.self_le_factorial t
  refine ⟨t.factorial,ht.trans htm,hNt.trans htm,
    Nat.dvd_factorial (by positivity) hut, ?_, ?_⟩
  · have h₀ : density 2 ≤ 1 := by
      have hz : density 0 = 1 := by simp [density, Nat.primesBelow]
      exact (density_anti (Nat.zero_le 2)).trans_eq hz
    have h₁ : density (t+1) < 1 :=
      (density_anti (Nat.succ_le_succ ht)).trans_lt ((density_step Nat.prime_two).trans_le h₀)
    rw [← factorial_density] at h₁
    have h := Nat.factorial_pos t
    exact_mod_cast (div_lt_one (by positivity : (0 : ℝ) < ((t.factorial^2:ℕ):ℝ))).mp h₁
  · rw [factorial_density]
    exact ⟨above_cutoff _,hL _ (Nat.le_succ_of_le hLt)⟩

end LatinSelect
end
