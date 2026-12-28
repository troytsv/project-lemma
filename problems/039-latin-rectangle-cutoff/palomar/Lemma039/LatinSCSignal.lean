module

public import Lemma039.LatinSCWay
public import Lemma039.LatinSCCollision
public import Lemma039.LatinDiscBand

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E] {p m : ℕ} [Fact p.Prime] [NeZero m]

def narrow (E : Type*) [Fintype E] (p : ℕ) [Fact p.Prime] (A : ℝ) :=
  cover p A {0} (rho E p)

def cost (τ : E → E) (a c : E) (d e : ZMod m) (x y j : ZMod p) :=
  let V := halo p τ a c (arg d)
  let A := arg d + arg e
  let B := arg d - arg e
  way (narrow E p A) (slit E p A) V x (x+y) j +
  way (narrow E p B) (slit E p B) V x (x-y) j + flag (y=x ∧ d=e)

omit [NeZero m] in
theorem cost_nn (τ : E → E) (a c : E) (d e : ZMod m) (x y j : ZMod p) :
    0 ≤ cost τ a c d e x y j :=
  add_nonneg (add_nonneg (way_nn ..) (way_nn ..)) (flag_nn _)

private theorem route {x y j : ZMod p} {V : Finset (ZMod p)} {A B : ℝ} {E : Type*} [Fintype E]
    (h : min (score A (j*(x+y))) (score B (j*(x-y))) ≤ rho E p ∨
      min (score A (j*(x+y))) (score B (j*(x-y))) ≤ delta E p ∧ j*x ∈ V) :
    (j*(x+y) ∈ narrow E p A ∨ j*(x+y) ∈ slit E p A ∧ j*x ∈ V) ∨
      (j*(x-y) ∈ narrow E p B ∨ j*(x-y) ∈ slit E p B ∧ j*x ∈ V) := by
  simp only [narrow,slit,strip_mem]
  simp only [min_le_iff] at h
  tauto

/-- A zero multiplier is possible only on the minus sign. It forces a phase collision. -/
theorem cost_one {T : Finset (ZMod p)} (hT : Transversal T) {x y : ZMod p}
    (hx : x ∈ T) (hy : y ∈ T) (j : ZMod p)
    (τ : E → E) (a c : E) (d e : ZMod m)
    (hρ : rho E p ≤ delta E p) (hδ : delta E p < 1/(m:ℝ))
    (h : |score (arg d) (j*x) - score (arg e) (j*y)| ≤ rho E p ∨
      |score (arg d) (j*x) - score (arg e) (j*y)| ≤ delta E p ∧
        j*x ∈ halo p τ a c (arg d)) : 1 ≤ cost τ a c d e x y j := by
  have hp : x+y ≠ 0 := by
    intro he
    exact hT.neg_notMem hy ((eq_neg_of_add_eq_zero_left he) ▸ hx)
  have eq := LatinDisc.strip_gap (arg d) (arg e) (j*x) (j*y)
  rw [LatinDisc.gap, ← mul_add, ← mul_sub] at eq
  rw [eq] at h
  unfold cost
  dsimp only
  rcases route h with plus|minus
  · exact (way_one hp plus).trans ((le_add_of_nonneg_right (way_nn ..)).trans
      (le_add_of_nonneg_right (flag_nn _)))
  by_cases hm : x-y = 0
  · have hd : score (arg d - arg e) (j*(x-y)) ≤ delta E p := by
      rcases minus with t|t
      · exact (strip_mem.mp t).trans hρ
      · exact strip_mem.mp t.1
    rw [hm, mul_zero, score_zero] at hd
    have he : y=x ∧ d=e := ⟨(sub_eq_zero.mp hm).symm, separated (hd.trans_lt hδ)⟩
    rw [flag_one he]
    exact le_add_of_nonneg_left (add_nonneg (way_nn ..) (way_nn ..))
  · exact (way_one hm minus).trans ((le_add_of_nonneg_left (way_nn ..)).trans
      (le_add_of_nonneg_right (flag_nn _)))

end LatinStrict
end
