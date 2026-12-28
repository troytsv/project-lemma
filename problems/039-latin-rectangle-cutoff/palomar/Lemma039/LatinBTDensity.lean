module

public import Lemma039.LatinBTDouble
public import Lemma039.Labels

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {E : Type*} {m p : ℕ}

def label (z : E → H m) (U : E × ZMod p) : G m p := (z U.1, U.2)

variable [Fintype E] [NeZero m] [Fact p.Prime]

def thin (z : E → H m) : Prop := ∀ a, (univ.filter fun i => z i = a).card ≤ 2

variable {z : E → H m}

theorem phase_mass (hz : thin z) (f : H m → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ i : E, f (z i)) ≤ 2 * ∑ a : H m, f a := by
  rw [← sum_fiberwise univ z, mul_sum]
  apply sum_le_sum
  intro a _
  rw [sum_congr (g := fun _ => f a) rfl (fun i hi => by rw [(mem_filter.mp hi).2]),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz a) (hf _)

theorem label_mass (hz : thin z) (T : Finset (ZMod p)) (f : G m p → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ i ∈ symbols E T, f (label z i)) ≤ 2 * ∑ x, f x := by
  rw [symbols,sum_product, Fintype.sum_prod_type]
  refine (phase_mass hz (fun a => ∑ j ∈ T, f (a,j)) (fun _ => sum_nonneg fun _ _ => hf _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => hf _)) (by norm_num)

def move {m p : ℕ} (neg : Bool) (W : G m p) : Equiv.Perm (G m p) :=
  if neg then (Equiv.neg _).trans (Equiv.addLeft W) else Equiv.addLeft W

theorem moved_mass (hz : thin z) (T : Finset (ZMod p)) (W : G m p) (a : Bool)
    (f : G m p → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i ∈ symbols E T, f (move a W (label z i))) ≤ 2 * ∑ x, f x := by
  refine (label_mass hz T (fun x => f (move a W x)) (fun _ => hf _)).trans_eq ?_
  rw [Equiv.sum_comp (move a W) f]

theorem doubled_mass (hp : 2 < p) (hz : thin z) (T : Finset (ZMod p)) (f : G m p → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ i ∈ symbols E T, f (label z i + label z i)) ≤ 8 * ∑ x, f x := by
  refine (label_mass hz T (fun x => f (x+x)) (fun _ => hf _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (double_sum hp f hf) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end LatinBetween
end
