module

public import Lemma039.Ratios
public import Lemma039.Keys

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {I E : Type*} [Fintype I] [Fintype E] {m p : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x y : ZMod p}

/-- A common finite law on calibration choices. Its existence with small
    errors is a separate hypothesis, not part of the finite identity. -/
structure Law (I : Type*) [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  sum_one : ∑ i, w i = 1

variable (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)

def mixture (a c : E) (b : H m) (s t : ZMod p) :=
  ∑ i, μ.w i * midDist z (g i) a c b s t

def observation (T : Finset (ZMod p)) (u v : E × ZMod p) :=
  rowDataMean m T (fun q => ∑ i, μ.w i * |rowMid T z (g i) q u - rowMid T z (g i) q v|)

theorem mixture_symmetric (p : ℕ) [Fact p.Prime] (a c : E) :
    symmetricData (p := p) (mixture μ z g a c) := by
  intro b hb s t
  apply sum_congr rfl
  intro i _
  rw [mid_symmetric p z (g i) a c b hb s t]

variable {z g} {τ : E → E}

theorem observation_eq (hT : Transversal T)
    (hg : ∀ i, Compatible τ z (g i)) (a c : E) (x y : ZMod p) :
    observation μ z g T (a,x) (c,y) =
      rowDataMean m T (fun q => mixture μ z g a c q.1 (q.2*x) (q.2*y)) := by
  unfold observation rowDataMean
  congr 1
  apply sum_congr rfl
  rintro ⟨b,j⟩ hq
  have hj := (mem_product.mp hq).2
  apply sum_congr rfl
  intro i _
  rw [(hg i).row_mid hT hj, (hg i).row_mid hT hj]
  rfl

theorem observation_line (hT : Transversal T) (hx : x ∈ T)
    (hg : ∀ i, Compatible τ z (g i)) (a c : E) (y : ZMod p) :
    observation μ z g T (a,x) (c,y) =
      rowMean m (fun b => lineMean (y/x) (mixture μ z g a c b)) := by
  rw [observation_eq μ hT hg,physical_to_line hT hx y _ (mixture_symmetric μ z g p a c)]

variable [DecidableEq E]

theorem observation_exact (hT : Transversal T) (hx : x ∈ T)
    (hg : ∀ i, Compatible τ z (g i)) (a c : E) (y : ZMod p) :
    observation μ z g T (a,x) (c,y) -
        (target (symbols E T).card + mismatch τ z a c / (3*width p)) =
      calibrationError τ a c (mixture (p := p) μ z g a c) +
        variation (mixture μ z g a c) (z a) (z c) (y/x) +
          biasError (z a) (z c) (y/x) := by
  rw [observation_eq μ hT hg]
  exact transfer_exact hT hx y τ z a c _ (mixture_symmetric μ z g p a c)

theorem observation_sum (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T)
    (hg : ∀ i, Compatible τ z (g i)) (a c : E) {e : ℝ}
    (havg : ∑ r ∈ regular p, |variation (mixture μ z g a c) (z a) (z c) r| ≤
      (regular p).card * e) :
    ∑ y ∈ T.erase x, |observation μ z g T (a,x) (c,y) -
        (target (symbols E T).card + mismatch τ z a c / (3*width p))| ≤
      (T.erase x).card * (|calibrationError τ a c (mixture (p := p) μ z g a c)| +
        2*e + 1/(width p)^2) := by
  simp only [observation_eq μ hT hg]
  exact transfer_sum hp hT hx τ z a c _ (mixture_symmetric μ z g p a c) havg

/-- Full phase classes. Distinct labels, including the same-base case.
    No approximation is assumed here. Both analytic error terms remain visible. -/
theorem full_observation (hp : 5 ≤ p) (hT : Transversal T)
    (hu : p.Coprime m) (γ : I → H m → ℝ → ℝ)
    (hγ : ∀ i, Compatible Neg.neg id (γ i))
    {u v : H m × ZMod p} (huT : u ∈ symbols (H m) T) (hvT : v ∈ symbols (H m) T)
    (hne : u ≠ v) :
    observation μ id γ T u v - target (symbols (H m) T).card =
      calibrationError Neg.neg u.1 v.1 (mixture (p := p) μ id γ u.1 v.1) +
        variation (mixture μ id γ u.1 v.1) u.1 v.1 (v.2/u.2) +
          indicator u.1 v.1 / (p * width p) := by
  obtain ⟨a,x⟩ := u
  obtain ⟨c,y⟩ := v
  rw [observation_eq μ hT hγ]
  exact transfer_coprime hp hT hu huT hvT hne _ (mixture_symmetric μ id γ p a c)

end LatinPhase
end
