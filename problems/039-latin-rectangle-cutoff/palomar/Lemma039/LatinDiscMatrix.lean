module

public import Lemma039.LatinDiscRemainder

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

variable {F G : ℝ → ℝ} {z w : ZMod p → ℝ} {l d : ℝ}

theorem main_profile (hp : 5 ≤ p) (x y : ℝ) (hf : Controlled F l)
    (hg : Controlled G l) :
    rMass (p := p) (shifted x y (center x F G)) ≤
      (2*l + flagCost p * (2*l*2)) * slopeCost p := by
  have hfg := controlled_sub hf hg
  refine (slice_cost hp x y (center x F G)).trans
    (mul_le_mul_of_nonneg_right (add_le_add (score_sup hfg x (0:ZMod p)) ?_) (slopeCost_nn p))
  exact mul_le_mul_of_nonneg_left (score_tv hfg x) (zero_le_one.trans (flagCost_ge p))

theorem drift_cost (hp : 5 ≤ p) (x y : ℝ) (hg : Controlled G l) :
    rMass (p := p) (fun s t => drift x y G s t * errorSign x y s t) ≤
      (2*(levels p * (l+l*2)))*slopeCost p := by
  apply rm_mul (drift x y G) (errorSign x y) _ (sg_cost hp x y)
  rw [two_mul]
  exact (rm_sub _ _).trans (add_le_add
    (rm_right _ (score_sup hg y) (score_tv hg y))
    (rm_left _ (score_sup hg x) (score_tv hg x)))

def smoothPrice (p : ℕ) (l : ℝ) : ℝ :=
  ((2*l + flagCost p * (2*l*2)) + 2*(levels p*(l+l*2))) * slopeCost p

def roughPrice (p : ℕ) (d : ℝ) : ℝ :=
  2*(slopeCost p * (Real.sqrt ((p-3:ℕ):ℝ)*d))

theorem model_total (hp : 5 ≤ p) (x y : ℝ) (hf : Controlled F l) (hg : Controlled G l)
    (hz : ∀ s, |z s| ≤ d) (hw : ∀ s, |w s| ≤ d) :
    total (regular p) (model x y F G z w) ≤ smoothPrice p l + roughPrice p d := by
  let R := regular p
  let f := errorSign (p := p) x y
  have hR : ∀ r ∈ R, r ≠ 0 := fun r h => ((regular_mem r).mp h).1
  have hd := (abs_nonneg _).trans (hz 0)
  have hs : rMass f * (Real.sqrt R.card * d) ≤
      slopeCost p * (Real.sqrt ((p-3:ℕ):ℝ)*d) := by
    rw [show R.card = p-3 from regular_card hp]
    exact mul_le_mul_of_nonneg_right (sg_cost hp x y) (by positivity)
  have h1 := (total_le R _).trans (main_profile hp x y hf hg)
  have h2 := (total_le R _).trans (drift_cost hp x y hg)
  have h3 := (total_left R f z hz).trans hs
  have h4 := (total_right R hR f w hw).trans hs
  have h12 := (total_add R _ _).trans (add_le_add h1 h2)
  have h34 := (total_sub R _ _).trans (add_le_add h3 h4)
  refine ((total_add R _ _).trans (add_le_add h12 h34)).trans_eq ?_
  unfold smoothPrice roughPrice
  ring

def smallPrice (p : ℕ) (l A d : ℝ) : ℝ :=
  12*(2*slip l A d)*(radius A d+1/(p:ℝ))

theorem remainder_total {A : ℝ} (x y : ℝ) (hf : Amplitude F A) (hg : Amplitude G A)
    (hLip : Controlled G l)
    (hz : ∀ s, |z s| ≤ d) (hw : ∀ s, |w s| ≤ d) :
    total (regular p) (residue x y F G z w) ≤ (regular p).card * smallPrice p l A d := by
  have hl := controlled_nn hLip
  have hA := amp_nn hf
  have hd := (abs_nonneg _).trans (hz 0)
  have h := band_cost x y (radius_nn hA hd)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (slip_nn hl hA hd)) _ (residue_bound x y hf hg hLip hz hw)
  exact (sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]; rfl)

end LatinDisc
