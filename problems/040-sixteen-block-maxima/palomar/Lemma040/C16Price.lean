module

public import Lemma040.C16Weight
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Capacity16.Weighted
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

/-- Keep every point carrying the given label, including repeated patterns. -/
def load (A : Finset (Finset Nat)) (w : Finset Nat → Nat) (i : Nat) : Nat :=
  ∑ S ∈ A.filter (fun S => i ∈ S), w S

theorem load_le (h : Weighted k v A w) (i : Nat) (hi : i ∈ range 16) :
    load A w i ≤ k := by
  rw [load,sum_filter]
  exact h.cap i hi

/-- Count the charges of a natural price vector first by point type, then by label. -/
theorem price_eq (h : Weighted k v A w) (p : Nat → Nat) :
    (∑ S ∈ A, (∑ i ∈ S, p i) * w S) =
      ∑ i ∈ range 16, p i * load A w i := by
  calc
    _ = ∑ S ∈ A, ∑ i ∈ range 16, p i * (if i ∈ S then w S else 0) := by
      refine sum_congr rfl fun S hs => ?_
      simp only [mul_ite,mul_zero]
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.sub S hs),sum_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [load,sum_filter,mul_sum]

theorem price_le (h : Weighted k v A w) (p : Nat → Nat) :
    (∑ S ∈ A, (∑ i ∈ S, p i) * w S) ≤ (∑ i ∈ range 16, p i) * k := by
  rw [h.price_eq,sum_mul]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (h.load_le i hi)

theorem incidences (h : Weighted k v A w) : (∑ S ∈ A, S.card * w S) ≤ 16*k := by
  simpa only [← card_eq_sum_ones,card_range] using h.price_le (fun _ => 1)

theorem on_mask (h : Weighted k v A w) (F : Finset Nat) (sub : F ⊆ range 16) :
    (∑ S ∈ A, (S ∩ F).card * w S) ≤ F.card * k := by
  have bound := h.price_le (fun i => if i ∈ F then 1 else 0)
  simp only [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter] at bound
  rwa [inter_eq_right.mpr sub] at bound

end Capacity16.Weighted
