module

public import Lemma039.Primitive
public import Lemma039.FoldLaw

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def delta {E : Type*} [DecidableEq E] (a c : E) : ℝ := if a = c then 1 else 0

def origin (x y : ℝ) := |folded x - folded y|
def kernel (x y : ℝ) := ell (folded x) + ell (folded y) - 1/3 - origin x y

theorem kernel_eq (x y : ℝ) : kernel x y = 2 * beta (x-y) + 2 * beta (x+y) := by
  rw [kernel,origin,ell_folded,ell_folded,fold_identity]
  ring

variable {m : ℕ} [NeZero m]

def K (b a c : H m) := kernel (theta b a) (theta b c)

theorem K_eq (b a c : H m) :
    K b a c = 2 * beta (theta b (a-c)) + 2 * beta (theta b (a+c)) := by
  rw [K, kernel_eq, (theta_sub _ _ _).beta_eq, (theta_add _ _ _).beta_eq]

theorem K_mean (a c : H m) :
    rowMean m (fun b => K b a c) = (delta a c + delta a (-c)) / 3 := by
  simp only [K_eq, rowMean_add, rowMean_mul, primitive_mean, sub_eq_zero,
    add_eq_zero_iff_eq_neg, delta]
  split <;> split <;> norm_num

theorem self_opposite_mean (a : H m) (ha : a = -a) :
    rowMean m (fun b => K b a a) = 2 / 3 := by
  rw [K_mean,← ha]
  norm_num [delta]

end LatinPhase
end
