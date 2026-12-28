module

public import Lemma040.SLData

@[expose] public section

namespace Capacity16.Pencil7.Pay
open Finset
set_option autoImplicit false

/-- Reserve mass `M` on each required mask after scaling all weights by `L`.
    Only the excess over the common price `d` has to be reserved separately. -/
theorem reserve {B J : Family} {u c : Mask → Nat} {d L M : Nat}
    (sub : J ⊆ B) (unit : ∀ X ∈ J, M ≤ L*u X) (minimum : ∀ X ∈ B, d ≤ c X) :
    L * (d * (∑ X ∈ B, u X)) + M * (∑ X ∈ J, c X) ≤
      L * (∑ X ∈ B, c X * u X) + M * (J.card*d) := by
  let e : Mask → Nat := fun X => c X - d
  have price : ∀ X ∈ B, c X = d + e X :=
    fun X hx => (Nat.add_sub_of_le (minimum X hx)).symm
  have requiredCost : (∑ X ∈ J, c X) = J.card*d + (∑ X ∈ J, e X) := by
    calc
      _ = ∑ X ∈ J, (d + e X) := sum_congr rfl fun X hx => price X (sub hx)
      _ = _ := by rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
  have totalCost : (∑ X ∈ B, c X * u X) =
      d * (∑ X ∈ B, u X) + (∑ X ∈ B, e X * u X) := by
    calc
      _ = ∑ X ∈ B, (d * u X + e X * u X) := by
        refine sum_congr rfl fun X hx => ?_
        rw [price X hx, Nat.add_mul]
      _ = _ := by rw [sum_add_distrib, mul_sum]
  have excess : M * (∑ X ∈ J, e X) ≤ L * (∑ X ∈ B, e X * u X) := by
    calc
      _ ≤ L * (∑ X ∈ J, e X * u X) := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun X hx => ?_
        calc
          _ ≤ L * u X * e X := Nat.mul_le_mul_right (e X) (unit X hx)
          _ = _ := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left L (sum_le_sum_of_subset sub)
  rw [requiredCost, totalCost, Nat.mul_add, Nat.mul_add,
    Nat.add_comm (M * (J.card*d)), ← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) excess) (Nat.le_refl _)

/-- Clear the denominator `k` in the common reserve test for 65/19 and 82/24. -/
theorem smaller {k v d s t n cost : Nat} (pos : 0 < k) (lower : 82*k ≤ 24*v)
    (cap : 24*((4*k-v)/3) ≤ 4*k)
    (paid : 24*(d*v) + k*cost ≤ 24*(s*k+t*((4*k-v)/3)) + k*(n*d)) :
    82*d + cost ≤ 24*s + 4*t + n*d := by
  have lo : k * (82*d) ≤ 24*(d*v) := by
    calc
      _ = d * (82*k) := by ac_rfl
      _ ≤ d * (24*v) := Nat.mul_le_mul_left d lower
      _ = _ := by ac_rfl
  have hi : 24 * (t*((4*k-v)/3)) ≤ k * (4*t) := by
    calc
      _ = t * (24*((4*k-v)/3)) := by ac_rfl
      _ ≤ t * (4*k) := Nat.mul_le_mul_left t cap
      _ = _ := by ac_rfl
  refine Nat.le_of_mul_le_mul_left ?_ pos
  simp only [Nat.mul_add]
  refine le_trans (Nat.add_le_add lo (Nat.le_refl _)) (le_trans paid ?_)
  rw [Nat.mul_add]
  refine Nat.add_le_add (Nat.add_le_add ?_ hi) (Nat.le_refl _)
  exact le_of_eq (by ac_rfl)

end Capacity16.Pencil7.Pay
