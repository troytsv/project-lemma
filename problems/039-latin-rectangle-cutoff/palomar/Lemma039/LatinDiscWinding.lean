module

public import Lemma039.LatinDiscSlice

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc
variable {p : ℕ}

theorem folded_le_abs (x : ℝ) : folded x ≤ 2*|x| := by
  have h (y : ℝ) (hy : 0 ≤ y) : folded y ≤ 2*y := by
    have ht : (0:ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.mpr hy
    unfold folded
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (by linarith only [ht, Int.fract_add_floor y])) (by norm_num)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; exact h x hx
  · rw [abs_of_nonpos hx, ← folded_neg x]; exact h (-x) (neg_nonneg.mpr hx)

theorem folded_reach (y : ℝ) : ∃ n : ℤ, folded y = 2*|y-(n:ℝ)| := by
  have h := Int.fract_add_floor y
  rw [folded]
  rcases le_total (Int.fract y) (1-Int.fract y) with h1|h1
  · refine ⟨⌊y⌋, ?_⟩
    rw [min_eq_left h1, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
    linarith only [h]
  · refine ⟨⌊y⌋+1, ?_⟩
    rw [min_eq_right h1, Int.cast_add, Int.cast_one, abs_of_nonpos
      (sub_nonpos.mpr (Int.lt_floor_add_one y).le)]
    linarith only [h]

theorem folded_lip (x y : ℝ) : |folded x - folded y| ≤ 2 * |x-y| := by
  have ub (u v : ℝ) : folded u - folded v ≤ 2 * |u-v| := by
    obtain ⟨n, hn⟩ := folded_reach v
    have e : folded (u-n) = folded u := by
      simpa only [sub_add_cancel] using (folded_add_int (u-n) n).symm
    have h := folded_le_abs (u-n)
    rw [e] at h
    linarith only [hn,h,abs_sub_le u v (n:ℝ)]
  have t := ub y x
  rw [abs_sub_comm y x] at t
  exact abs_le.mpr ⟨by linarith only [t], ub x y⟩

theorem score_v [Fact p.Prime] (x : ℝ) : vTotal (score (p := p) x) ≤ 2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h (s : ZMod p) : |score x (s+1) - score x s| ≤ 2 / (p:ℝ) := by
    have ha : Period ((arg s + x) + (1:ℝ)/p) (arg (s+1) + x) := by
      have he : Period ((1:ℝ)/p) (arg (1 : ZMod p)) := by simpa using arg_nat p 1
      rw [add_right_comm]
      exact (((Period.refl _).add he).trans (arg_add s 1)).add (Period.refl x)
    rw [score, score, ← ha.folded_eq]
    apply (folded_lip _ _).trans_eq
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    ring
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'])

def Controlled (F : ℝ → ℝ) (l : ℝ) : Prop :=
  (∀ u, 0 ≤ u → u ≤ 1 → |F u| ≤ l) ∧
  (∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |F u-F v| ≤ l*|u-v|)

theorem controlled_nn {F : ℝ → ℝ} {l : ℝ} (hF : Controlled F l) : 0 ≤ l :=
  (abs_nonneg _).trans (hF.1 0 le_rfl zero_le_one)

theorem controlled_scale {F : ℝ → ℝ} {l e : ℝ} (hF : Controlled F l) (he : 0 ≤ e) :
    Controlled (fun u => e * F u) (e*l) := by
  constructor
  · intro u hu hv
    rw [abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (hF.1 _ hu hv) he
  · intro u v hu h1 hv h2
    rw [← mul_sub, abs_mul, abs_of_nonneg he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.2 _ _ hu h1 hv h2) he

theorem controlled_sub {F G : ℝ → ℝ} {l : ℝ} (hF : Controlled F l)
    (hG : Controlled G l) : Controlled (fun u => G u - F u) (2*l) := by
  constructor
  · intro u hu hv
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hG.1 _ hu hv) (hF.1 _ hu hv))
  · intro u v hu h1 hv h2
    rw [sub_sub_sub_comm, two_mul, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hG.2 _ _ hu h1 hv h2) (hF.2 _ _ hu h1 hv h2))

theorem score_sup {F : ℝ → ℝ} {l : ℝ} (hF : Controlled F l) (x : ℝ) (s : ZMod p) :
    |F (score x s)| ≤ l := hF.1 _ (folded_bounds _).1 (folded_bounds _).2

theorem score_lip {F : ℝ → ℝ} {l : ℝ} (hF : Controlled F l) (x y : ℝ) (s t : ZMod p) :
    |F (score x s) - F (score y t)| ≤ l*|gap x y s t| :=
  hF.2 _ _ (folded_bounds _).1 (folded_bounds _).2 (folded_bounds _).1 (folded_bounds _).2

theorem score_tv [Fact p.Prime] {F : ℝ → ℝ} {l : ℝ} (hF : Controlled F l) (x : ℝ) :
    vTotal (p := p) (fun s => F (score x s)) ≤ l*2 := by
  have h := sum_le_sum (s := univ) (fun (s : ZMod p) _ => score_lip hF x x (s+1) s)
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (score_v x) (controlled_nn hF))

end LatinDisc
