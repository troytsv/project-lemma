module

public import Lemma036.GcdMean
public import Lemma036.Fold

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

def arcMean (u v : ZMod m) := (∑ j, arc (u + j * v)) / (m:ℚ)

theorem arc_error (u v : ZMod m) :
    |arcMean u v - (m:ℚ)^2/6| ≤ cost v / 6 := by
  let d := v.val.gcd m
  let t := u.val % d
  have ht : (t:ℚ) ≤ d := by
    exact_mod_cast (Nat.mod_lt u.val (Nat.gcd_pos_of_pos_right v.val (NeZero.pos m))).le
  have ht0 : 0 ≤ (t:ℚ) := by positivity
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold arcMean
  rw [arc_sum,mul_div_cancel_left₀ _ hm]
  change |((m:ℚ)^2-(d:ℚ)^2)/6 + t*((d:ℚ)-t) - (m:ℚ)^2/6| ≤ (d:ℚ)^2/6
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg ht0 (sub_nonneg.mpr ht)]
  · nlinarith [sq_nonneg ((d:ℚ)-2*t),sq_nonneg (d:ℚ)]

def foldSum (p q : Route m) := ∑ j : ZMod m, |fold (point p j) - fold (point q j)|

theorem fold_decomp (p q : Route m) :
    foldSum p q =
      2*arcMean (p.1+q.1) ((p.2:ZMod m)+(q.2:ZMod m)) +
      2*arcMean (p.1-q.1) ((p.2:ZMod m)-(q.2:ZMod m)) -
        arcMean (p.1+p.1) ((p.2:ZMod m)+(p.2:ZMod m)) -
        arcMean (q.1+q.1) ((q.2:ZMod m)+(q.2:ZMod m)) := by
  have hp := NeZero.pos m
  apply mul_left_cancel₀ (show (m:ℚ) ≠ 0 by positivity)
  unfold foldSum arcMean
  simp only [mul_sum,folded_identity,sum_sub_distrib,sum_add_distrib]
  have ha (r s : Route m) (j : ZMod m) : point r j + point s j =
      r.1 + s.1 + j*((r.2:ZMod m)+s.2) := by unfold point; ring
  have hb (r s : Route m) (j : ZMod m) : point r j - point s j =
      r.1 - s.1 + j*((r.2:ZMod m)-s.2) := by unfold point; ring
  simp_rw [ha,hb]
  simp only [← mul_sum]
  field_simp

theorem folded_pair (p q : Route m) :
    |foldSum p q - (m:ℚ)^2/3| ≤
      (2 * cost ((p.2:ZMod m)+(q.2:ZMod m)) + 2 * cost ((p.2:ZMod m)-(q.2:ZMod m)) + 8) / 6 := by
  rw [fold_decomp]
  have h₁ := abs_le.mp (arc_error (p.1+q.1) ((p.2:ZMod m)+(q.2:ZMod m)))
  have h₂ := abs_le.mp (arc_error (p.1-q.1) ((p.2:ZMod m)-(q.2:ZMod m)))
  have h₃ := abs_le.mp (arc_error (p.1+p.1) ((p.2:ZMod m)+(p.2:ZMod m)))
  have h₄ := abs_le.mp (arc_error (q.1+q.1) ((q.2:ZMod m)+(q.2:ZMod m)))
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,twice_cost p.2,twice_cost q.2]

theorem fold_expected (hm : sigma m ≤ 4) (p : Route m) :
    avg (fun q : Route m => |foldSum p q - (m:ℚ)^2/3|) ≤ (128*m+8)/6 := by
  refine le_trans (ave_mono (folded_pair p)) ?_
  simp only [div_eq_inv_mul,ave_mul,ave_add,ave_const]
  linarith only [route_add hm p.2,route_sub hm p.2]

end LatinGrid
