module

public import Lemma039.LatinBTDensity

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {E : Type*} [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]
    {z : E → H m}

def totalSq (m p : ℕ) [NeZero m] [Fact p.Prime] :=
  ∑ X : G m p, ∑ Y : G m p, (prodMean X Y)^2

theorem face_mass (hz : thin z) (T : Finset (ZMod p)) (a b : Bool) :
    (∑ w ∈ symbols E T, ∑ u ∈ symbols E T, ∑ v ∈ symbols E T,
      (prodMean (move a (label z w) (label z u)) (move b (label z w) (label z v)))^2)
      ≤ (symbols E T).card * (4 * totalSq m p) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro w _
  let U (u : E × ZMod p) := move a (label z w) (label z u)
  have h (u : E × ZMod p) (_ : u ∈ symbols E T) :=
    moved_mass hz T (label z w) b (fun y => (prodMean (U u) y)^2) (fun _ => sq_nonneg _)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  have k := moved_mass hz T (label z w) a (fun x => ∑ y, (prodMean x y)^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
    (by unfold totalSq; ring)

theorem spoke_mass (hp : 2 < p) (hz : thin z) (T : Finset (ZMod p)) (a : Bool) :
    (∑ w ∈ symbols E T, ∑ u ∈ symbols E T,
      (prodMean (label z w + label z w) (move a (label z w) (label z u)))^2)
      ≤ 16 * totalSq m p := by
  have h (w : E × ZMod p) (_ : w ∈ symbols E T) :=
    moved_mass hz T (label z w) a
      (fun y => (prodMean (label z w + label z w) y)^2) (fun _ => sq_nonneg _)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  have k := doubled_mass hp hz T (fun x => ∑ y, (prodMean x y)^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
    (by unfold totalSq; ring)

end LatinBetween
end
