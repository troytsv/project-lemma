module

public import Lemma036.Painting

@[expose] public section

open Finset LatinGrid LatinRectangle
noncomputable section
namespace LatinLimit
variable {k n N : ℕ}

def loss (P : Layout k N) (u v : Fin N) := |rowDist P u v - center k N|

theorem off_diagonal (P : Layout k n) :
    2 * raw P = ∑ x, ∑ y, if x = y then 0 else loss P x y :=
  raw_twice P

theorem total_loss (P : Layout k N) :
    ∑ u, ∑ v, loss P u v = 2*raw P + N*center k N := by
  have eq (u v : Fin N) : loss P u v =
      (if u = v then 0 else loss P u v) + (if u = v then center k N else 0) := by
    by_cases h : u = v
    · subst v
      have h0 : 0 ≤ center k N := by unfold center; positivity
      simp [loss,rowDist,abs_of_nonneg h0]
    · simp [h]
  rw [off_diagonal]
  conv_lhs =>
    arg 2
    ext u
    arg 2
    ext v
    rw [eq]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

/-- Two distinct draws give a uniform pair of parents, with replacement.
When the parents coincide, their distance is zero but the loss is the center. -/
theorem draw_pair [NeZero N] (P : Layout k N) {x y : Fin n} (h : x ≠ y) :
    avg (fun g : Fin n → Fin N => loss P (g x) (g y)) =
      2*raw P/(N:ℚ)^2 + center k N/N := by
  rw [ave_pair h (loss P)]
  simp only [avg, Fintype.card_fin, ← sum_divide, total_loss]
  have hN : (0:ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  field_simp

theorem ordered_count (n : ℕ) (c : ℚ) :
    (∑ x : Fin n, ∑ y : Fin n, if x = y then 0 else c) = n*((n:ℚ)-1)*c := by
  have eq (x y : Fin n) : (if x = y then 0 else c) = c - (if x = y then c else 0) := by
    split <;> simp
  simp only [eq, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- This sum counts each unordered pair twice. -/
theorem drawn_total [NeZero N] (P : Layout k N) (n : ℕ) :
    avg (fun g : Fin n → Fin N =>
      ∑ x, ∑ y, if x = y then 0 else loss P (g x) (g y)) =
      n*((n:ℚ)-1)*(2*raw P/(N:ℚ)^2 + center k N/N) := by
  simp only [ave_sum]
  rw [← ordered_count]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · simp only [h,ite_true,ave_const]
  · simp [h,draw_pair P h]

end LatinLimit
end
