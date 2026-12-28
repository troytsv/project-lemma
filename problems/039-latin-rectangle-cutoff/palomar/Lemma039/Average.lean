module

public import Lemma039.Independent
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open Finset
namespace LatinGrid
variable {α β ι : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

theorem ave_const (r : ℚ) : avg (fun _ : α => r) = r := by
  have hc := Fintype.card_pos (α := α)
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

omit [Nonempty α] in
theorem ave_mono {f g : α → ℚ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

omit [Nonempty α] in
theorem ave_add (f g : α → ℚ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

omit [Nonempty α] in
theorem ave_sub (f g : α → ℚ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

omit [Nonempty α] in
theorem ave_mul (c : ℚ) (f : α → ℚ) :
    avg (fun a => c * f a) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem sum_divide (s : Finset ι) (f : ι → ℚ) (b : ℚ) :
    (∑ x ∈ s, f x) / b = ∑ x ∈ s, f x / b := by
  simp only [div_eq_mul_inv, sum_mul]

omit [Nonempty α] in
theorem ave_sum (s : Finset ι) (f : α → ι → ℚ) :
    avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
  unfold avg
  rw [sum_comm, sum_divide]

omit [Nonempty α] [Nonempty β] in
theorem ave_prod (f : α × β → ℚ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_divide, div_div, mul_comm]

omit [Nonempty α] [Nonempty β] in
theorem ave_comm (f : α → β → ℚ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← sum_divide, ← sum_divide, div_div, div_div, sum_comm, mul_comm]

theorem ave_le {f : α → ℚ} {b : ℚ} (h : ∀ x, f x ≤ b) : avg f ≤ b :=
  (ave_mono (g := fun _ => b) h).trans_eq (ave_const b)

theorem ave_has (f : α → ℚ) : ∃ x, f x ≤ avg f := by
  by_contra! h
  have ht := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun x _ => h x)
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  have hc := Fintype.card_pos (α := α)
  unfold avg at ht
  field_simp at ht
  exact lt_irrefl _ ht

theorem abs_from_sq (f : α → ℚ) (b : ℚ) :
    2*b * avg (fun a => |f a|) ≤ avg (fun a => f a ^ 2) + b^2 := by
  rw [← ave_mul, ← ave_const (α := α) (b^2), ← ave_add]
  apply ave_mono
  intro a
  nlinarith [sq_nonneg (|f a|-b), sq_abs (f a)]

end LatinGrid
