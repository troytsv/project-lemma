module

public import Lemma039.LatinRealizeTie
public import Lemma039.LatinRealizeEnergy

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

variable {I : Type*} [Fintype I] {k n : ℕ}

def realize (f : Fin k → I → Fin n → ℝ) (a : Fin k → I × Bool) : LatinGrid.Layout k n :=
  fun r => place (f r) (a r)

def Tight (f : Fin k → I → Fin n → ℝ) (Z : Fin k → Fin n → ℝ) (D : ℝ) :=
  ∀ r i x, |mass (f r i) x-Z r x|+(tieSize (f r i) x-1)/2 ≤ D

omit [Fintype I] in
theorem stays {f : Fin k → I → Fin n → ℝ} {Z : Fin k → Fin n → ℝ} {D : ℝ}
    (h : Tight f Z D) (a : Fin k → I × Bool) (r : Fin k) (x : Fin n) :
    |pos (realize f a r) x-Z r x| ≤ D :=
  nearby _ _ _ (h r (a r).1 x)

def noise (μ : Law I) (f : I → Fin n → ℝ) (s : I × Bool) (e : Fin n × Fin n) :=
  gap (place f s) e.1 e.2 - expected μ f e.1 e.2

theorem select_rows (μ : Law I) (f : Fin k → I → Fin n → ℝ)
    (Z : Fin k → Fin n → ℝ) {D : ℝ} (hD : 0 ≤ D) (hz : Tight f Z D) :
    ∃ a : Fin k → I × Bool, (∀ r, 0 < μ.w (a r).1) ∧
      (∑ e ∈ darts n, |∑ r, noise μ (f r) (a r) e|) ≤
        2*D*Real.sqrt k*(darts n).card := by

  let v (r : Fin k) := noise μ (f r)
  have h1 r (e : Fin n × Fin n) : ∑ i, (splitLaw μ).w i * v r i e = 0 :=
    centered (splitLaw μ) (fun j => gap (place (f r) j) e.1 e.2)
  have h2 r (e : Fin n × Fin n) : ∑ i, (splitLaw μ).w i * (v r i e)^2 ≤ (2*D)^2 := by
    apply variance (splitLaw μ) (fun j => gap (place (f r) j) e.1 e.2)
      (z := |Z r e.1-Z r e.2|)
    intro i
    exact dist_ref _ (Z r) (fun x => nearby _ _ _ (hz r i.1 x)) _ _
  obtain ⟨a,ha,h⟩ := choose_l1 (splitLaw μ) (darts n) v hD h1 h2
  exact ⟨a,fun r => split_pos μ _ (ha r),h⟩

theorem ties_total (μ : Law I) (f : Fin k → I → Fin n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (ht : ∀ r i x, tieSize (f r i) x ≤ L) :
    (∑ e ∈ darts n, |∑ r, (expected μ (f r) e.1 e.2 - observed μ (f r) e.1 e.2)|) ≤
      k * (n * L^2) := by
  refine (sum_le_sum (fun e _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (fun r _ => tie_law μ (f r) hL (ht r))).trans_eq (by simp)

end LatinRealize
