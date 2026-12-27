module

public import Lemma036.Odds

@[expose] public section

open Finset
namespace LatinGrid
variable {ι α : Type} [Fintype α] [Nonempty α]

omit [Nonempty α] in
theorem ave_right (f : α → ℚ) (c : ℚ) :
    avg (fun a => f a * c) = avg f * c := by
  simp_rw [mul_comm _ c,ave_mul]

omit [Nonempty α] in
theorem ave_div (f : α → ℚ) (c : ℚ) :
    avg (fun a => f a / c) = avg f / c := by
  simp_rw [div_eq_mul_inv,ave_right]

variable [Fintype ι] [DecidableEq ι]

theorem independent_prod (s : Finset ι) (f : ι → α → ℚ) :
    avg (fun g : ι → α => ∏ i ∈ s, f i (g i)) = ∏ i ∈ s, avg (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,ave_const]
  | @insert i s hi ih =>
    have eq (a : α) (g : ι → α) :
        ∏ j ∈ s, f j (Function.update g i a j) = ∏ j ∈ s, f j (g j) := by
      apply prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji]
    rw [resample i]
    simp only [prod_insert hi,Function.update_self,eq,ave_mul,ih]
    exact ave_right _ _

def ntotal (f : ι → α → ℕ) (g : ι → α) := ∑ i, f i (g i)

def powerPair (r : ℚ) (f : α → ℕ) := avg fun u => avg fun v => r^(f u) / r^(f v)

theorem total_power_pair (r : ℚ) (f : ι → α → ℕ) :
    powerPair r (ntotal f) = ∏ i, powerPair r (f i) := by
  have eq (g h : ι → α) : r^(ntotal f g) / r^(ntotal f h) =
      ∏ i, (r^(f i (g i)) / r^(f i (h i))) := by
    simp only [ntotal,prod_div_distrib,← prod_pow_eq_pow_sum]
  unfold powerPair
  have mid (g : ι → α) :
      avg (fun h => r^(ntotal f g) / r^(ntotal f h)) =
        ∏ i, avg (fun v => r^(f i (g i)) / r^(f i v)) := by
    simp_rw [eq]
    exact independent_prod univ (fun i v => r^(f i (g i))/r^(f i v))
  simp_rw [mid]
  exact independent_prod univ (fun i u => avg (fun v => r^(f i u)/r^(f i v)))

theorem total_mean (f : ι → α → ℕ) :
    avg (fun g => (ntotal f g:ℚ)) = ∑ i, avg (fun u => (f i u:ℚ)) := by
  simp only [ntotal,Nat.cast_sum,ave_sum]
  exact sum_congr rfl (fun i _ => ave_at i (fun u => (f i u:ℚ)))

omit [Nonempty α] in
theorem total_symmetry (r : ℚ) (f : α → ℕ) :
    avg (fun v => avg (fun u => r^(f u) / r^(f v))) = powerPair r f :=
  (ave_comm (fun u v => r^(f u)/r^(f v))).symm

end LatinGrid
