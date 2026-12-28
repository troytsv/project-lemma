module

public import Lemma039.LatinRational
public import Lemma039.LatinDirections

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] {τ : E → E} {C N : ℝ}

theorem card_real_pos (E : Type*) [Fintype E] [Nonempty E] :
    0 < (Fintype.card E : ℝ) := by exact_mod_cast (Fintype.card_pos (α := E))

def transition (N : ℝ) (r : E × Bool → E → ℝ) (i j : E × Bool) :=
  (1 / (Fintype.card E : ℝ) + (if j.2 then -(r i j.1 / N) else r i j.1 / N)) / 2

variable [Nonempty E]

theorem transition_nonneg (r : E × Bool → E → ℝ) (np : 0 < N)
    (large : (Fintype.card E : ℝ) * C ≤ N) (small : ∀ i a, |r i a| ≤ C)
    (i j : E × Bool) : 0 ≤ transition N r i j := by
  have e : |r i j.1 / N| ≤ 1 / (Fintype.card E : ℝ) := by
    rw [abs_div, abs_of_pos np, div_le_div_iff₀ np (card_real_pos E), one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (small i j.1) (card_real_pos E).le).trans large
  rw [abs_le] at e
  unfold transition
  split <;> linarith only [e.1,e.2]

theorem transition_sum (N : ℝ) (r : E × Bool → E → ℝ) (i : E × Bool) :
    ∑ j, transition N r i j = 1 := by
  rw [Fintype.sum_prod_type]
  have one (a : E) : ∑ b, transition N r i (a,b) = 1 / (Fintype.card E : ℝ) := by
    simp only [Fintype.sum_bool, transition, Bool.false_eq_true, ↓reduceIte]
    ring
  simp only [one, sum_const, card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (card_real_pos E).ne'

variable [DecidableEq E]

def probe (τ : E → E) (N : ℝ) (i : E × Bool) (a : E) :=
  (if i.2 then N else -N) * projection τ i.1 a

omit [Nonempty E] in
theorem probe_even (ht : Function.Involutive τ) (N : ℝ) (i : E × Bool) (a : E) :
    probe τ N i (τ a) = probe τ N i a := by
  rw [probe,probe,projection_even ht]

omit [Nonempty E] in
theorem probe_sum (ht : Function.Involutive τ) (N : ℝ) (i : E × Bool) :
    ∑ a, probe τ N i a = 0 := by
  simp only [probe, ← mul_sum, projection_sum ht, mul_zero]

theorem probe_bound (τ : E → E) (np : 0 ≤ N) (i : E × Bool) (a : E) :
    |probe τ N i a| ≤ N := by
  rw [probe, abs_mul]
  have h : |if i.2 then N else -N| = N := by split <;> simp [abs_of_nonneg np]
  rw [h]
  exact mul_le_of_le_one_right np (projection_bound τ i.1 a)

omit [Nonempty E] in
theorem trivial_probes (ht : Function.Involutive τ)
    (hv : ∀ u : E → ℝ, (∀ a, u (τ a) = u a) → ∑ a, u a = 0 → u = 0)
    (N : ℝ) (i : E × Bool) : probe τ N i = 0 :=
  hv _ (probe_even ht N i) (probe_sum ht N i)

/-- Each pair of signs carries exactly 1/R of the next-step mass. Its imbalance
    cancels the error at this coordinate, after projection. -/
theorem transition_moment (ht : Function.Involutive τ) (np : 0 < N)
    (r : E × Bool → E → ℝ) (i : E × Bool) (a : E) :
    ∑ j, transition N r i j * probe τ N j a = -(∑ c, projection τ a c * r i c) := by
  rw [Fintype.sum_prod_type, ← sum_neg_distrib]
  apply sum_congr rfl
  intro c _
  simp only [Fintype.sum_bool, transition, probe, Bool.false_eq_true, ↓reduceIte,
    projection_symmetric ht c a]
  field_simp
  ring

/-- A finite convex combination of the projected observations is exactly zero.
    This works at the closed margin N = R C as long as N is positive. The input
    observations need not be even or centered. -/
theorem zero_hull (ht : Function.Involutive τ) (np : 0 < N)
    (large : (Fintype.card E : ℝ) * C ≤ N)
    (Y : E × Bool → E → ℝ) (close : ∀ i a, |Y i a - probe τ N i a| ≤ C) :
    ∃ μ : Law (E × Bool),
      (Fraction N → (∀ i a, Fraction (Y i a)) → ExactWeights μ) ∧
      ∀ a, ∑ i, μ.w i * (∑ c, projection τ a c * Y i c) = 0 := by
  let r (i : E × Bool) (a : E) := Y i a - probe τ N i a
  obtain ⟨μ, hμ, rat⟩ := stationary (transition N r) (transition_nonneg r np large close)
    (transition_sum N r)
  refine ⟨μ, ?_, fun a => ?_⟩
  · intro n y
    apply rat
    intro i j
    have sign : Fraction (if i.2 then N else -N) := by split; exact n; exact n.neg
    have err : Fraction (r i j.1) := (y i j.1).sub (sign.mul (Fraction.proj τ i.1 j.1))
    apply Fraction.div _ Fraction.two
    apply Fraction.add (Fraction.one.div (Fraction.nat _))
    split
    · exact (err.div n).neg
    · exact err.div n
  have step (i : E × Bool) :
      ∑ j, transition N r i j * probe τ N j a =
        probe τ N i a - ∑ c, projection τ a c * Y i c := by
    rw [transition_moment ht np]
    simp only [r, mul_sub, sum_sub_distrib,
      projection_fixed ht (probe τ N i) (probe_even ht N i) (probe_sum ht N i), neg_sub]
  have h := stationary_test _ μ hμ (fun i => probe τ N i a)
  simp only [step, mul_sub, sum_sub_distrib] at h
  exact sub_eq_self.mp h

theorem common_law (ht : Function.Involutive τ) (np : 0 < N)
    (large : (Fintype.card E : ℝ) * C ≤ N)
    (Y : E × Bool → E → ℝ) (close : ∀ i a, |Y i a - probe τ N i a| ≤ C)
    (even : ∀ i a, Y i (τ a) = Y i a) :
    ∃ μ : Law (E × Bool),
      (Fraction N → (∀ i a, Fraction (Y i a)) → ExactWeights μ) ∧
      ∀ a,
      ∑ i, μ.w i * Y i a = ∑ i, μ.w i * ((∑ c, Y i c) / (Fintype.card E : ℝ)) := by
  obtain ⟨μ, rat, h⟩ := zero_hull ht np large Y close
  refine ⟨μ, rat, fun a => ?_⟩
  have e (i : E × Bool) : ∑ c, projection τ a c * Y i c =
      Y i a - (∑ c, Y i c) / (Fintype.card E : ℝ) := by
    rw [projection_apply ht, even]
    ring
  have q := h a
  simp only [e, mul_sub, sum_sub_distrib] at q
  exact sub_eq_zero.mp q

end LatinCalibration
end
