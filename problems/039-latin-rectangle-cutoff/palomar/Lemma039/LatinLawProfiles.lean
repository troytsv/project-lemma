module

public import Lemma039.LatinLawMesh
public import Lemma039.LatinUniform
public import Lemma039.LatinDiscJoin
public import Lemma039.Population

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinLaw

/-- One fixed constant bounds the leading profiles, Lipschitz constants and remainders. -/
def bound (E : Type*) [Fintype E] : ℝ :=
  max 1 (max (lipK E) (midPrice (lipK E) (marginN E)))

theorem bound_ge (E : Type*) [Fintype E] : 1 ≤ bound E := le_max_left _ _
theorem bound_profile (E : Type*) [Fintype E] : lipK E ≤ bound E :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem bound_price (E : Type*) [Fintype E] :
    midPrice (lipK E) (marginN E) ≤ bound E :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem rate_nonneg (p : ℕ) [Fact p.Prime] {K : ℝ} (k : 1 ≤ K) :
    0 ≤ LatinDisc.rate p K := by
  have kp := zero_lt_one.trans_le k
  have dl := zero_lt_two.trans_le (LatinDisc.levels_ge p)
  have hw := wide p
  unfold LatinDisc.rate
  positivity

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E] {τ : E → E}

theorem controlled (ht : Function.Involutive τ) (a : E) :
    LatinDisc.Controlled (waveSum τ (root E) a) (bound E) := by
  constructor
  · exact fun t lo hi => ((standard ht).bound a t lo hi).trans (bound_profile E)
  · intro u v _ _ _ _
    exact ((standard ht).lip a v u).trans
      (mul_le_mul_of_nonneg_right (bound_profile E) (abs_nonneg _))

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

theorem actual_approx (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (z : E → H m) : LatinDisc.MidApprox p (bound E) z (maps p τ) (waveSum τ (root E)) := by
  intro i b _ a s _
  rw [← eps_eq]
  exact (expansion ht large z i b a s).trans
    (div_le_div_of_nonneg_right (bound_price E) (wide p).le)

/-- The slope sum is normalized by p−3. This holds for every shared law. -/
theorem change (ht : Function.Involutive τ) (hp : 5 ≤ p) (large : cutoff E ≤ width p)
    (z : E → H m) (μ : Law (E × Bool)) (a c : E) :
    ∑ r ∈ regular p, |variation (mixture μ z (maps p τ) a c) (z a) (z c) r| ≤
      (regular p).card * LatinDisc.rate p (bound E) :=
  LatinDisc.changed hp (bound_ge E) μ z (maps p τ) (waveSum τ (root E))
    (controlled ht) (actual_approx ht large z) a c

/-- The law comes from calibration. Neither the profiles nor the weights
    are reselected for a second class, a base pair or a slope. -/
theorem estimates (ht : Function.Involutive τ) (hp : 5 ≤ p) (large : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    ∃ μ : Law (E × Bool), ExactWeights μ ∧
      Estimates p τ z μ (maps p τ) (near E p) (bill E p) (LatinDisc.rate p (bound E)) := by
  obtain ⟨μ,r,h⟩ := phase_bridge ht large z neg
  exact ⟨μ,r,h _ (rate_nonneg p (bound_ge E)) (change ht hp large z μ)⟩

end LatinLaw
end
