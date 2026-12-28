module

public import Lemma039.LatinLawDecay

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinLaw

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E] {τ : E → E}
  {m p : ℕ} [NeZero m] [Fact p.Prime]

/-- For one rational law on 2C labels the population estimate holds
    simultaneously for every transversal. Neither injectivity nor disjoint
    classes of opposite phases are needed. -/
theorem population (ht : Function.Involutive τ) (hp : 5 ≤ p) (large : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    ∃ μ : Law (E × Bool), ExactWeights μ ∧
      Estimates p τ z μ (maps p τ) (near E p) (bill E p) (LatinDisc.rate p (bound E)) ∧
      ∀ T : Finset (ZMod p), Transversal T →
        |midBill μ z (maps p τ) T - aliasPrice z * (1-1/width p)| ≤
          ((rows m T).card:ℝ)/2 * LatinPhase.allowance p (symbols E T).card
            (near E p) (bill E p) (LatinDisc.rate p (bound E)) ∧
        |midBill μ z (maps p τ) T - aliasPrice z| ≤
          factor E m * (width p * LatinDisc.rate p (bound E)) := by
  obtain ⟨μ,rat,h⟩ := estimates ht hp large z neg
  refine ⟨μ,rat,h,fun T hT => ?_⟩
  have fin := centered h ht hp hT
  refine ⟨fin, (abs_sub_le _ (aliasPrice z * (1-1/width p)) _).trans ?_⟩
  have hrows : ((rows m T).card:ℝ)/2 = (B m:ℝ)/4 * width p := by
    rw [row_count, Nat.cast_mul, ← hT.real_card]
    ring
  have delta : |aliasPrice z * (1-1/width p) - aliasPrice z| =
      aliasPrice z * (1 / width p) := by
    rw [show aliasPrice z * (1-1/width p) - aliasPrice z =
        -(aliasPrice z * (1/width p)) by ring,abs_neg,abs_of_nonneg]
    exact mul_nonneg (alias_nonneg z) (div_nonneg zero_le_one (wide p).le)
  rw [hrows,mul_assoc] at fin
  rw [factor,add_mul,delta]
  refine add_le_add (fin.trans ?_) ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (allowance_rate E hp hT) (by positivity)
  · exact mul_le_mul (alias_le z) ((width_inv p).trans (eps_rate E hp))
      (div_nonneg zero_le_one (wide p).le) (by positivity)

/-- The threshold precedes the choice of p, equivariant labeling and sign
    representatives. The law may depend on p and on the labeling. -/
theorem small (E : Type*) [Fintype E] [Nonempty E] [DecidableEq E] (m : ℕ) [NeZero m]
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p →
    ∀ τ : E → E, Function.Involutive τ → ∀ z : E → H m, (∀ a, z (τ a) = -z a) →
    ∃ μ : Law (E × Bool), ExactWeights μ ∧
      Estimates p τ z μ (maps p τ) (near E p) (bill E p) (LatinDisc.rate p (bound E)) ∧
      ∀ T : Finset (ZMod p), Transversal T → |midBill μ z (maps p τ) T - aliasPrice z| < η := by
  have f := factor_nonneg E m
  have f' : 0 < factor E m + 1 := by positivity
  obtain ⟨N,n5,nr⟩ := LatinDisc.tail_rate (bound_ge E) (div_pos hη f')
  refine ⟨max N ⌈cutoff E + 1⌉₊, n5.trans (le_max_left _ _), ?_⟩
  intro p _ hN τ ht z neg
  obtain ⟨n,c⟩ := max_le_iff.mp hN
  have large : cutoff E ≤ width p :=
    le_sub_iff_add_le.mpr ((Nat.le_ceil _).trans (by exact_mod_cast c))
  obtain ⟨μ,rat,h,a⟩ := population ht (n5.trans n) large z neg
  refine ⟨μ,rat,h,fun T hT => lt_of_le_of_lt (a T hT).2 ?_⟩
  have r := (lt_div_iff₀ f').mp (nr p n)
  have w := mul_nonneg (wide p).le (rate_nonneg p (bound_ge E))
  linarith only [r,w]

omit [NeZero m] [Nonempty E] in
theorem no_alias {z : E → H m} (inj : Function.Injective z) : aliasPrice z = 0 := by
  have e (a c : E) : collision z a c = 0 := by simp [collision, delta, inj.eq_iff]
  simp [aliasPrice,e]

theorem copy_price (S : Finset (H m)) :
    aliasPrice (forgetCopy S) =
      2 * (B m:ℝ) * S.card / (3 * ((m:ℝ)^2 + S.card)^2) := by
  rw [aliasPrice,collision_total,card_copies,Nat.cast_add,Nat.cast_pow]
  ring

/-- In particular, an extra copy of any invariant subset has this exact
    limiting charge, without requiring that the subset be proper. -/
theorem copies {S : Finset (H m)} (hs : Stable Neg.neg S) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p →
    ∃ μ : Law (Copies S × Bool), ExactWeights μ ∧
      ∀ T : Finset (ZMod p), Transversal T →
      |midBill μ (forgetCopy S) (maps p (copyNeg hs)) T -
        2 * (B m:ℝ) * S.card / (3 * ((m:ℝ)^2 + S.card)^2)| < η := by
  obtain ⟨N,h,a⟩ := small (Copies S) m hη
  refine ⟨N,h,fun p _ hp => ?_⟩
  obtain ⟨μ,rat,_,u⟩ := a p hp _ (copy_involution hs) _ (copy_phase hs)
  exact ⟨μ,rat,by rw [← copy_price]; exact u⟩

end LatinLaw
end
