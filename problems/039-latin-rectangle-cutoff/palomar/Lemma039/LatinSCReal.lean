module

public import Lemma039.LatinSCAggregate
public import Lemma039.LatinSCOrder

@[expose] public section

open Finset LatinPhase LatinCalibration LatinBetween
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E] {τ : E → E}
  {m p n k : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {z : E → H m}

def cellCost (τ : E → E) (z : E → H m) (U V : E × ZMod p) (q : H m × ZMod p) :=
  cost τ U.1 V.1 (dot q.1 (z U.1)) (dot q.1 (z V.1)) U.2 V.2 q.2

/-- Each actual comparison is dominated by a count independent of every draw. -/
theorem one_fault (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (cap : Sizes E m p) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (draw : Fin k → E × Bool)
    (P : Fin k → Equiv.Perm (Fin n))
    (order : LatinRef.Ordered z (fun i => maps p τ (draw i)) r c P) (i : Fin k) (u w : Fin n) :
    fault (entry z r c) P i u w ≤ cellCost τ z (c u).val (c w).val (r i).val := by
  unfold fault
  split
  · exact cost_nn ..
  rename_i fail
  let f := entry z r c i
  have back (h : f u < f w) :
      maps p τ (draw i) (c w).val.1 (f w) ≤ maps p τ (draw i) (c u).val.1 (f u) :=
    le_of_not_gt fun e => fail (Or.inl ⟨h, order i u w e⟩)
  have forth (h : f w < f u) :
      maps p τ (draw i) (c u).val.1 (f u) ≤ maps p τ (draw i) (c w).val.1 (f w) :=
    le_of_not_gt fun e => fail (Or.inr ⟨h, order i w u e⟩)
  have bounds (y : Fin n) : 0 ≤ f y ∧ f y ≤ 1 := folded_bounds _
  have h := nearby ht large (draw i) _ _ (bounds u) (bounds w) back forth
  have hρ : rho E p ≤ delta E p :=
    (le_add_of_nonneg_left (mul_nonneg (eps_pos p).le (root_pos E).le)).trans (profiles large).1
  refine cost_one hT (mem_product.mp (c u).property).2 (mem_product.mp (c w).property).2
    (r i).val.2 τ _ _ _ _ hρ cap.separate ?_
  exact h.imp_right (fun t => ⟨t.1,in_cover.mpr t.2⟩)

theorem pair_faults (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (cap : Sizes E m p) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (draw : Fin k → E × Bool)
    (P : Fin k → Equiv.Perm (Fin n))
    (order : LatinRef.Ordered z (fun i => maps p τ (draw i)) r c P) (u w : Fin n) :
    (badCount (entry z r c) P u w)^2 ≤
      B m * ∑ b ∈ L m, (LatinStrict.bill T τ z b (c u).val (c w).val)^2 := by
  let D (b : H m) := LatinStrict.bill T τ z b (c u).val (c w).val
  have nn : 0 ≤ badCount (entry z r c) P u w := by
    refine sum_nonneg fun _ _ => ?_
    unfold fault
    split <;> norm_num
  have ub : badCount (entry z r c) P u w ≤ ∑ b ∈ L m, D b := by
    refine (sum_le_sum fun i _ => one_fault ht large cap hT r c draw P order i u w).trans_eq ?_
    rw [sum_read r (cellCost τ z (c u).val (c w).val), rows,sum_product]
    rfl
  have cs := sum_mul_sq_le_sq_mul_sq (L m) (fun _ => (1:ℝ)) D
  simp only [one_mul, one_pow, sum_const,nsmul_eq_mul,card_L,mul_one] at cs
  exact (pow_le_pow_left₀ nn ub 2).trans cs

end LatinStrict
end
