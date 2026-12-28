module

public import Lemma039.LatinDiscWinding
public import Lemma039.LatinDiscCount

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

theorem strip_gap (x y : ℝ) (s t : ZMod p) : |gap x y s t| =
    min (score (x+y) (s+t)) (score (x-y) (s-t)) := by
  let a := arg s + x
  let b := arg t + y
  have h := gap_abs ((a+b)/2) ((a-b)/2)
  rw [show (a+b)/2 + (a-b)/2 = a by ring, show (a+b)/2 - (a-b)/2 = b by ring,
    show 2*((a+b)/2) = a+b by ring, show 2*((a-b)/2) = a-b by ring] at h
  have e : folded (a+b) = score (x+y) (s+t) := by
    dsimp only [a,b]
    rw [add_add_add_comm]
    exact ((arg_add s t).add (Period.refl (x+y))).folded_eq
  have f : folded (a-b) = score (x-y) (s-t) := by
    dsimp only [a,b]
    rw [add_sub_add_comm]
    exact ((arg_sub s t).add (Period.refl (x-y))).folded_eq
  rw [e,f] at h
  exact h

def band (x y u : ℝ) (s t : ZMod p) : ℝ := if |gap x y s t| ≤ u then 1 else 0

theorem single_strip (x : ℝ) {u : ℝ} (hu : 0 ≤ u) (a : ZMod p) (ha : a ≠ 0) :
    (∑ s : ZMod p, if score x (a*s) ≤ u then (1:ℝ) else 0) ≤ 4*((p:ℝ)*u+1) := by
  have h := Equiv.sum_comp (Equiv.mulLeft₀ a ha)
    (fun s => if score x s ≤ u then (1:ℝ) else 0)
  have h0 := strip_count (p := p) x 0 hu
  simp only [sub_zero, abs_of_nonneg (folded_bounds _).1] at h0
  exact h.trans_le h0

theorem line_band (x y : ℝ) {u : ℝ} (hu : 0 ≤ u) (r : ZMod p) (hr : r ∈ regular p) :
    (∑ s, band x y u s (r*s)) ≤ 8*((p:ℝ)*u+1) := by
  obtain ⟨_,h1,h2⟩ := (regular_mem r).mp hr
  have h3 : 1 + r ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left h2
  have h4 := sub_ne_zero.mpr (Ne.symm h1)
  refine le_trans ?_ (((add_le_add (single_strip (x+y) hu (1+r) h3)
    (single_strip (x-y) hu (1-r) h4))).trans_eq (by ring))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [band, strip_gap, add_mul, sub_mul, one_mul]
  split
  · rename_i h
    rcases min_le_iff.mp h with h|h
    · rw [ite_eq_left h]
      split <;> norm_num
    · rw [ite_eq_left h]
      split <;> norm_num
  · split <;> split <;> norm_num

theorem product_band (x y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∑ s : ZMod p, ∑ t, band x y u s t) ≤ (p:ℝ)*(4*((p:ℝ)*u+1)) := by
  rw [sum_comm]
  have h (t : ZMod p) : (∑ s, band x y u s t) ≤ 4*((p:ℝ)*u+1) :=
    strip_count (p := p) x (score y t) hu
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by rw
    [sum_const, card_univ, ZMod.card, nsmul_eq_mul])

theorem band_cost (x y : ℝ) {u K : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K)
    (E : ZMod p → ZMod p → ℝ) (he : ∀ s t, |E s t| ≤ K*band x y u s t)
    (r : ZMod p) (hr : r ∈ regular p) :
    |allDiff r E| ≤ 12*K*(u+1/(p:ℝ)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ln : |∑ s, E s (r*s)| ≤ K*(8*((p:ℝ)*u+1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (line_band x y hu r hr) hK)
    rw [mul_sum]
    exact sum_le_sum (fun i _ => he i _)
  have sqe : |∑ s, ∑ t, E s t| ≤ K*((p:ℝ)*(4*((p:ℝ)*u+1))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_band (p := p) x y hu) hK)
    simp only [mul_sum]
    exact sum_le_sum (fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => he i j)))
  rw [allDiff]
  refine (abs_sub _ _).trans ?_
  simp only [abs_div, abs_of_pos hp]
  refine (add_le_add (div_le_div_of_nonneg_right ln hp.le)
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right sqe hp.le) hp.le)).trans_eq ?_
  field_simp
  ring

end LatinDisc
