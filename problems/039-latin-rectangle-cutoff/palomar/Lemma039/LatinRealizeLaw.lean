module

public import Lemma039.LatinRealizeDistance
public import Lemma039.LatinRealizeVariance

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize
variable {I : Type*} [Fintype I] {n : ℕ}

/-- One value and one reversal bit are shared across the entire row. -/
def splitLaw (μ : Law I) : Law (I × Bool) where
  w := fun j => μ.w j.1 / 2
  nonneg j := div_nonneg (μ.nonneg _) (by norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ μ.sum_one
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [add_halves]

theorem split_avg (μ : Law I) (f : I × Bool → ℝ) :
    avg (splitLaw μ) f = avg μ (fun i => (f (i,false) + f (i,true))/2) := by
  rw [avg,Fintype.sum_prod_type,avg]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  unfold splitLaw
  dsimp
  ring

theorem split_pos (μ : Law I) (s : I × Bool) (h : 0 < (splitLaw μ).w s) : 0 < μ.w s.1 := by
  change 0 < μ.w s.1/2 at h
  linarith only [h]

def place (f : I → Fin n → ℝ) (j : I × Bool) := layout (f j.1) j.2
def midGap (f : Fin n → ℝ) (x y : Fin n) := |mass f x - mass f y|
def expected (μ : Law I) (f : I → Fin n → ℝ) (x y : Fin n) :=
  avg (splitLaw μ) (fun j => gap (place f j) x y)
def observed (μ : Law I) (f : I → Fin n → ℝ) (x y : Fin n) :=
  avg μ (fun i => midGap (f i) x y)

theorem coin_mean (μ : Law I) (f : I → Fin n → ℝ) (x y : Fin n) :
    expected μ f x y = avg μ (fun i => coinGap (f i) x y) :=
  split_avg μ (fun j => gap (place f j) x y)

end LatinRealize
