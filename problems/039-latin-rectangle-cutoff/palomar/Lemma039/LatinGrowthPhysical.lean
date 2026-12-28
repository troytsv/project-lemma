module

public import Lemma039.LatinGrowthBudget
public import Lemma039.LatinGrowthNormalize
public import Lemma039.LatinRefActual

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinGrowth

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
  {m p : ℕ} [NeZero m] [Fact p.Prime] {τ : E → E}

theorem primitive_le (m : ℕ) [NeZero m] : B m ≤ m^2 := by
  rw [← card_L m, ← card_H m]
  exact card_le_univ _

/-- One law precedes all transversals. The chosen order, finite price and
    interval counts are facts about one particular system of permutations. -/
theorem physical (hm : 2 ≤ m) (hp : 5 ≤ p) (band : m^96 ≤ p)
    (hb : B m < Fintype.card E) (hc : Fintype.card E ≤ 2*m^2)
    (ht : Function.Involutive τ) (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    ∃ μ : Law (E × Bool), ExactWeights μ ∧
      Estimates p τ z μ (maps p τ) (near E p) (bill E p) (LatinDisc.rate p (LatinLaw.bound E)) ∧
      ∀ T : Finset (ZMod p), Transversal T →
       |midBill μ z (maps p τ) T - LatinLaw.aliasPrice z| ≤
         LatinLaw.factor E m * (width p * LatinDisc.rate p (LatinLaw.bound E)) ∧
       ∀ k N : ℕ, ∀ (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols E T)),
        ∃ (w : Fin k → (E × Bool) × Bool) (P : LatinGrid.Layout k N),
         (∀ i, 0 < μ.w (w i).1) ∧
         P = LatinRealize.realize (LatinRealize.pull z (maps p τ) r c) w ∧
         LatinRef.Ordered z (fun i => maps p τ (w i).1) r c P ∧
         (∀ i x, |((P i x).val:ℝ)+1/2-
           (N:ℝ)*LatinRealize.reference (LatinOrdered.anchor p τ z) r c i x| ≤ LatinOrdered.drift E) ∧
         (LatinGrid.raw P:ℝ) ≤ (N:ℝ)^3*midBill μ z (maps p τ) T +
           (k:ℝ)*N*(Fintype.card E:ℝ)^2/2 + 2*LatinOrdered.drift E*Real.sqrt k*(N.choose 2) ∧
         (LatinGrid.raw P:ℝ)/(N:ℝ)^3 ≤ LatinLaw.aliasPrice z +
           7000 * LatinLaw.factor E m * (LatinLaw.bound E)^3 *
             (LatinDisc.levels p)^3 / Real.sqrt (width p) +
           (B m:ℝ) / width p +
           LatinOrdered.drift E*Real.sqrt k*((N:ℝ)-1)/(N:ℝ)^2 ∧
         (LatinGrid.raw P:ℝ)/(N:ℝ)^3 ≤ LatinLaw.aliasPrice z +
           (2:ℝ)^96*(LatinDisc.levels p)^3/(m:ℝ)^9 ∧
         ∀ (x : Fin N) (a b : ℕ), a ≤ b →
           (LatinGrid.window P x a b:ℝ) ≤
             LatinRef.rate m E (LatinRef.slope p (lipK E))*((b:ℝ)-a) + 4*(B m:ℝ) +
               2*LatinRef.rate m E (LatinRef.slope p (lipK E))*LatinRef.pad E (marginN E) := by
  have bu := primitive_le m
  obtain ⟨cut,f,u,D⟩ := coefficients E m hm hc bu
  obtain ⟨growth,b⟩ := range_bounds hm hp band
  have large := cut.trans growth
  obtain ⟨μ,rat,est,mid⟩ := LatinLaw.population ht hp large z neg
  refine ⟨μ,rat,est,?_⟩
  intro T hT
  have j := (mid T hT).2
  refine ⟨j,?_⟩
  intro k N r c
  obtain ⟨w,P,sup,defn,ord,dist,raw⟩ := LatinOrdered.at_law ht large z neg μ hT r c
  have sharp := normalize hT r c P raw j
  refine ⟨w,P,sup,defn,ord,dist,raw,sharp,sharp.trans ?_,
    LatinRef.realized_window ht large z neg hT r c (fun i => (w i).1) P ord⟩
  obtain ⟨kr,nr,dn,hn⟩ := sizes hT r c
  have kN : (k:ℝ) ≤ N := by
    have v := mul_le_mul_of_nonneg_right (show (B m:ℝ) ≤ Fintype.card E by exact_mod_cast hb.le)
      (wide p).le
    linarith only [kr,nr,v]
  exact pay (by exact_mod_cast (show 1 ≤ m by omega)) (wide p) (by exact_mod_cast hn) kN
    (le_trans (by norm_num) (LatinDisc.levels_ge p)) b dn (by exact_mod_cast bu) f
    (zero_le_one.trans (LatinLaw.bound_ge E)) u D

end LatinGrowth
end
