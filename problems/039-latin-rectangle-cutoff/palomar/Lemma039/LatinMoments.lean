module

public import Lemma039.LatinLinear
public import Lemma039.LatinTents
public import Lemma039.LatinExistRule

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {S : Finset ℝ} {p : ℕ} [Fact p.Prime]

theorem sMean_sub (f g : ZMod p → ℝ) :
    sMean (fun s => f s - g s) = sMean f - sMean g := by
  rw [sMean,sMean,sMean,sum_sub_distrib,sub_div]

theorem sMean_add (f g : ZMod p → ℝ) :
    sMean (fun s => f s + g s) = sMean f + sMean g := by
  rw [sMean,sMean,sMean,sum_add_distrib,add_div]

theorem sMean_mul (d : ℝ) (f : ZMod p → ℝ) :
    sMean (fun s => d * f s) = d * sMean f := by
  rw [sMean,sMean, ← mul_sum, mul_div_assoc]

theorem sMean_mul_right (d : ℝ) (f : ZMod p → ℝ) :
    sMean (fun s => f s * d) = sMean f * d := by
  simp only [mul_comm _ d, sMean_mul]

theorem nested (D : ZMod p → ZMod p → ℝ) :
    sMean (fun s => sMean (D s)) = squareMean D := by
  simp only [sMean, ← sum_div, squareMean, squareSum, div_div, sq]

namespace Rule

theorem sum {U : Type*} (q : Rule S) (A : Finset U) (f : U → ℝ → ℝ) :
    q.val (fun t => ∑ s ∈ A, f s t) = ∑ s ∈ A, q.val (f s) := by
  rw [← map_sum]
  congr 1
  funext t
  exact (Finset.sum_apply t A f).symm

theorem div (q : Rule S) (d : ℝ) (f : ℝ → ℝ) :
    q.val (fun t => f t / d) = q.val f / d := by
  simp only [div_eq_inv_mul, q.mul]

theorem mean (q : Rule S) (f : ZMod p → ℝ → ℝ) :
    q.val (fun t => sMean (fun s => f s t)) = sMean (fun s => q.val (f s)) := by
  simp only [sMean,q.div,q.sum]

theorem baseline (q : Rule S) (h : 0 ∈ S) (a b c : ℝ) :
    q.val (poly a b c) = a + b/2 + c/3 := by
  have h' := q.moment 0 h le_rfl zero_le_one a b c
  rw [q.congr (g := poly a b c) (fun t ht _ => by simp [tail, ht.le])] at h'
  simpa only [prim, one_pow, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    mul_one, mul_zero, zero_div, add_zero,sub_zero] using h'

theorem hit_mass (q : Rule S) {x : ℝ} (hx : x ∈ S) (lo : 0 ≤ x) (hi : x ≤ 1) :
    q.val (hit x) = 1-x := by
  have h := q.moment x hx lo hi 1 0 0
  have f : tail x (poly 1 0 0) = hit x := by funext t; simp [tail,poly,hit]
  simpa [f,prim] using h

theorem hit_first (q : Rule S) {x : ℝ} (hx : x ∈ S) (lo : 0 ≤ x) (hi : x ≤ 1) :
    q.val (fun t => t * hit x t) = (1-x^2)/2 := by
  have e := q.moment x hx lo hi 0 1 0
  have f : (fun t => t * hit x t) = tail x (poly 0 1 0) := by
    funext t
    simp [hit,tail,poly,mul_ite]
  rw [f,e]
  unfold prim
  ring

theorem square (q : Rule S) (h : 0 ∈ S) :
    q.val (fun t => t^2) = 1/3 := by
  rw [← show poly 0 0 1 = fun t => t^2 by funext t; simp [poly], q.baseline h]
  ring

theorem first (q : Rule S) (h : 0 ∈ S) : q.val (fun t => t) = 1/2 := by
  rw [← show poly 0 1 0 = fun t => t by funext t; simp [poly], q.baseline h]
  ring

theorem linear_cost (q : Rule S) (h : 0 ∈ S) {x : ℝ} (hx : x ∈ S)
    (lo : 0 ≤ x) (hi : x ≤ 1) :
    q.val (fun t => (1-2*t)*(hit x t-t)) = ell x - 1/3 := by
  have e : (fun t => (1-2*t)*(hit x t-t)) =
      fun t => hit x t - t - 2*(t*hit x t) + 2*(t^2) := by funext t; ring
  rw [e,q.add,q.sub,q.sub,q.mul,q.mul,q.hit_mass hx lo hi,q.first h,
    q.hit_first hx lo hi,q.square h,ell]
  ring

theorem product_cost (q : Rule S) (h : 0 ∈ S) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (ux : 0 ≤ x ∧ x ≤ 1) (uy : 0 ≤ y ∧ y ≤ 1) :
    2 * q.val (fun t => (hit x t-t)*(hit y t-t)) =
      1/3 + (ell x - 1/3) + (ell y - 1/3) - |x-y| := by
  have e : (fun t => (hit x t-t)*(hit y t-t)) =
      fun t => hit (max x y) t - t*hit x t - t*hit y t + t^2 := by
    funext t
    have prod : hit x t * hit y t = hit (max x y) t := by
      simp only [hit,max_le_iff]
      by_cases a : x ≤ t <;> by_cases b : y ≤ t <;> simp [a,b]
    rw [← prod]
    ring
  rw [e,q.add,q.sub,q.sub,q.hit_first hx ux.1 ux.2,q.hit_first hy uy.1 uy.2,q.square h,ell,ell]
  rcases le_total x y with hxy|hyx
  · rw [max_eq_right hxy,q.hit_mass hy uy.1 uy.2,abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · rw [max_eq_left hyx,q.hit_mass hx ux.1 ux.2,abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

end Rule
end LatinCalibration
end
