import LatinFive
import LatinEmpirical

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

/-- The same signal and the same fixed list of 2R transformations are used
    throughout (5)–(7). Only the weights are chosen after p and z. -/
theorem calibration {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {τ : E → E} (ht : Function.Involutive τ)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (large : cutoff E ≤ width p) :
    let G := waveSum τ (root E)
    let g := maps p τ
    let F := profile p (standard ht) (marginN E)
    (∀ a, G a 0 = 0 ∧ G a 1 = 0 ∧ G (τ a) = G a) ∧
    (∀ t, ∑ a, G a t = 0) ∧
    (∀ a, Riemann (fun t => (1-2*t)*G a t) 0) ∧
    (∀ a c, Riemann (fun t => G a t * G c t) (projection τ a c / 3)) ∧
    (∀ a u v, |G a v - G a u| ≤ lipK E * |v-u|) ∧
    (∀ i, Compatible τ z (g i)) ∧
    (∀ i, Balanced (F i) (g i)) ∧
    (∀ i b a t, 0 ≤ t → t ≤ 1 → |cdf p z (g i) b a t - F i a t| ≤ 14 / width p) ∧
    (∀ i b a, Riemann (fun t => (1-2*t)*(cdf p z (g i) b a t-t)) (cost p z (g i) b a)) ∧
    (∀ i b a c, Riemann (fun t => cdf p z (g i) b a t + cdf p z (g i) b c t -
      2 * cdf p z (g i) b a t * cdf p z (g i) b c t)
      (squareMean (p := p) (midDist z (g i) a c b))) ∧
    (∀ i a, |width p * err p z (g i) a - probe τ (marginN E) i a| ≤ 14) ∧
    (∀ i b (u : E × ZMod p), (tieCount (full E p) (entries z (g i) b) u : ℝ) ≤
      2 * (Fintype.card E : ℝ)) ∧
    (∀ i b a (s : ZMod p), let v := score (theta b (z a)) s
       |mid z (g i) b a s - (v - eps p * G a v)| ≤ midPrice (lipK E) (marginN E) / width p) ∧
    CloseRanks p z g (near E p) ∧
    ∃ μ : Law (E × Bool), ExactWeights μ ∧
      (∀ a, |∑ i, μ.w i * err p z (g i) a| ≤ 1/(3*width p^2)) ∧
      ∀ a c, |calibrationError (p := p) τ a c (mixture μ z g a c)| ≤ bill E p := by
  have bal (i : E × Bool) : Balanced (profile p (standard ht) (marginN E) i) (maps p τ i) :=
    balance ht (standard ht) (margin_pos E).le (ready (K := lipK E) (N := marginN E) large) i
  refine ⟨fun a => ⟨((standard ht).ends a).1,((standard ht).ends a).2,(standard ht).even a⟩,
    (standard ht).zero,(five ht).1,(five ht).2,(standard ht).lip,
    choice_sym p ht (standard ht) (marginN E) z neg,bal,fun i => cdf_close p (bal i) z,
    fun i => cost_integral p z (maps p τ i),fun i => distance_integral p z (maps p τ i),
    fun i => err_shift p (standard ht) (marginN E) i (bal i) z,
    fun i b u => tie_cap (bal i) z b u,expansion ht large z,
    maps_close ht large z,main_law ht large z neg⟩

end LatinCalibration
end
