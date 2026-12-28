module

public import Lemma039.LatinDiscMatrix

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def actualMean (D : ZMod p → ZMod p → ℝ) : ℝ :=
  (∑ r ∈ regular p, |lineMean r D - squareMean D|) / ((p-3:ℕ):ℝ)

def priceWith (p : ℕ) (l A d : ℝ) : ℝ :=
  (smoothPrice p l + roughPrice p d) / ((p-3:ℕ):ℝ) +
  smallPrice p l A d + 6*radius A d/(p:ℝ)

def price (p : ℕ) (l d : ℝ) := priceWith p l l d

theorem actual_erase (hp : 5 ≤ p) (D : ZMod p → ZMod p → ℝ) {M : ℝ}
    (hD : ∀ s t, |D s t| ≤ M) :
    actualMean D ≤ total (regular p) D / ((p-3:ℕ):ℝ) + 6*M/(p:ℝ) := by
  have hn : (0:ℝ) < ((p-3:ℕ):ℝ) := by exact_mod_cast (show 0 < p-3 by omega)
  have h (r : ZMod p) :
      |lineMean r D - squareMean D| ≤ |allDiff r D| + 6*M/(p:ℝ) := by
    have e := abs_sub_le (lineMean r D - squareMean D) (allDiff r D) 0
    rw [sub_zero,sub_zero] at e
    exact e.trans (by rw [add_comm]; exact add_le_add le_rfl (axes_cost r D hD))
  rw [actualMean]
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := regular p) (fun i _ => h i)) hn.le).trans_eq ?_
  rw [sum_add_distrib, add_div, sum_const, regular_card hp, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn.ne', total]

variable {F G : ℝ → ℝ} {z w : ZMod p → ℝ} {l d : ℝ}

theorem all_scores {A : ℝ} (hp : 5 ≤ p) (x y : ℝ) (hf : Controlled F l) (hg : Controlled G l)
    (hc : Amplitude F A) (he : Amplitude G A)
    (hz : ∀ s, |z s| ≤ d) (hw : ∀ s, |w s| ≤ d) :
    actualMean (change x y (closeRank x F z) (closeRank y G w)) ≤ priceWith p l A d := by
  have hn : (0:ℝ) < ((p-3:ℕ):ℝ) := by exact_mod_cast (show 0 < p-3 by omega)
  let D := change x y (closeRank x F z) (closeRank y G w)
  have splitD : D = fun s t => model x y F G z w s t + residue x y F G z w s t := by
    funext s t
    dsimp only [D, residue]
    ring
  have h := (total_add (regular p) _ _).trans (add_le_add (model_total hp x y hf hg hz hw)
    (remainder_total x y hc he hg hz hw))
  rw [← splitD, regular_card hp] at h
  refine (actual_erase hp D (change_bound x y hc he hz hw)).trans ?_
  rw [priceWith]
  refine add_le_add ((div_le_div_of_nonneg_right h hn.le).trans_eq ?_) le_rfl
  rw [add_div, mul_div_cancel_left₀ _ hn.ne']

theorem star_congr {D E : ZMod p → ZMod p → ℝ}
    (h : ∀ s t, s ≠ 0 → t ≠ 0 → D s t = E s t) : actualMean D = actualMean E := by
  have sqe : squareMean D = squareMean E := by
    have q : squareSum D = squareSum E :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
        h i j (LatinPhase.mem_star.mp hi) (LatinPhase.mem_star.mp hj)
    rw [squareMean,squareMean,q]
  rw [actualMean, actualMean, sqe]
  congr 1
  apply sum_congr rfl
  intro r hr
  have hn := ((regular_mem r).mp hr).1
  have eq : lineSum r D = lineSum r E := by
    apply sum_congr rfl
    intro s hs
    have h0 := LatinPhase.mem_star.mp hs
    exact h s (r*s) h0 (mul_ne_zero hn h0)
  rw [lineMean,lineMean,eq]

def Faithful (x : ℝ) (F : ℝ → ℝ) (X : ZMod p → ℝ) (d : ℝ) : Prop :=
  ∀ s, s ≠ 0 → |X s - (score x s - F (score x s))| ≤ d

theorem extend_error (x : ℝ) (F : ℝ → ℝ) (X : ZMod p → ℝ) (hd : 0 ≤ d)
    (hx : Faithful x F X d) :
    ∃ z, (∀ s : ZMod p, |z s| ≤ d) ∧ ∀ s, s ≠ 0 → X s = closeRank x F z s := by
  let z (s : ZMod p) := if s = 0 then 0 else X s - (score x s - F (score x s))
  refine ⟨z, ?_, ?_⟩
  · intro s
    dsimp only [z]
    split
    · simpa only [abs_zero] using hd
    · exact hx s ‹s ≠ 0›
  · intro s hs
    dsimp only [closeRank,z]
    rw [ite_eq_right hs]
    ring

theorem separated_bound {A : ℝ} (hp : 5 ≤ p) (x y : ℝ) (hf : Controlled F l) (hg : Controlled G l)
    (hc : Amplitude F A) (he : Amplitude G A)
    (X Y : ZMod p → ℝ) (hd : 0 ≤ d) (hx : Faithful x F X d) (hy : Faithful y G Y d) :
    actualMean (change x y X Y) ≤ priceWith p l A d := by
  obtain ⟨a,ha,hae⟩ := extend_error _ _ _ hd hx
  obtain ⟨b,hb,hbe⟩ := extend_error _ _ _ hd hy
  refine le_trans (le_of_eq (star_congr ?_)) (all_scores hp x y hf hg hc he ha hb)
  intro s t hs ht
  rw [change,change,hae s hs,hbe t ht]

theorem displacement_bound (hp : 5 ≤ p) (x y : ℝ) (hf : Controlled F l) (hg : Controlled G l)
    (X Y : ZMod p → ℝ) (hd : 0 ≤ d) (hx : Faithful x F X d) (hy : Faithful y G Y d) :
    actualMean (change x y X Y) ≤ price p l d :=
  separated_bound hp x y hf hg hf.1 hg.1 X Y hd hx hy

end LatinDisc
