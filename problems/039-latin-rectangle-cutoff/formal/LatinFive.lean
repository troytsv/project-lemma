import LatinIntegral
import LatinUniform

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

private theorem mult_bound {a b c d P Q L M t : ℝ} (ap : |a| ≤ P)
    (dq : |d| ≤ Q) (ac : |a-c| ≤ L*t) (bd : |b-d| ≤ M*t) :
    |a*b-c*d| ≤ (P*M + L*Q)*t := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ap bd (abs_nonneg _) ((abs_nonneg _).trans ap))
    (mul_le_mul ac dq (abs_nonneg _) ((abs_nonneg _).trans ac))).trans ?_
  exact le_of_eq (by ring)

private theorem linear_integral {f : ℝ → ℝ} {A K : ℝ} (k : 0 ≤ K)
    (size : ∀ u, 0 ≤ u → u ≤ 1 → |f u| ≤ K)
    (lip : ∀ u v, |f v - f u| ≤ K*|v-u|)
    (S₀ : Finset ℝ) (exact_on : ∀ {S : Finset ℝ} (q : Rule S), S₀ ⊆ S →
      q.val (fun t => (1-2*t)*f t) = A) : Riemann (fun t => (1-2*t)*f t) A := by
  refine riemann_exact (L := 1*K + 2*K) (by positivity) ?_ S₀ exact_on
  intro u v h0 h1 h2 h3
  apply mult_bound (abs_le.mpr ⟨by linarith only [h1],by linarith only [h0]⟩)
    (size v h2 h3) _ (lip v u)
  rw [show 1 - 2*u - (1 - 2*v) = -(2*(u-v)) by ring,
    abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem control_integral : Riemann (fun t => (1-2*t)*control t) 1 :=
  linear_integral (by norm_num : (0:ℝ) ≤ 32) control_bound control_lip controlCuts
    (fun q h => control_moment q h)

variable {E : Type*} [Fintype E] [DecidableEq E] {τ : E → E}

theorem Signal.integrals (f : Signal τ) :
    (∀ a, Riemann (fun t => (1-2*t)*f.G a t) 0) ∧
    (∀ a c, Riemann (fun t => f.G a t * f.G c t) (projection τ a c / 3)) := by
  refine ⟨fun a => linear_integral f.nonneg (f.bound a) (f.lip a) f.knots
    (fun q h => f.first q h a),fun a c => ?_⟩
  have k := f.nonneg
  refine riemann_exact (L := f.K*f.K + f.K*f.K) (by positivity) ?_ f.knots
    (fun q h => f.gram q h a c)
  intro u v u0 u1 v0 v1
  exact mult_bound (f.bound a u u0 u1) (f.bound c v v0 v1) (f.lip a v u) (f.lip c v u)

/-- (5) with actual Riemann integrals and the same explicit tents used for (6) and (7). -/
theorem five [Nonempty E] (ht : Function.Involutive τ) :
    (∀ a, Riemann (fun t => (1-2*t)*waveSum τ (root E) a t) 0) ∧
    ∀ a c, Riemann (fun t => waveSum τ (root E) a t * waveSum τ (root E) c t)
      (projection τ a c / 3) := (standard ht).integrals

end LatinCalibration
end
