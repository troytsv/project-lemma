module

public import Lemma039.LatinDiscCost
public import Lemma039.RawLines

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def regular (p : ℕ) [Fact p.Prime] := ((LatinPhase.star p).erase 1).erase (-1)

theorem regular_mem (r : ZMod p) : r ∈ regular p ↔ r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by
  simp only [regular, mem_erase, LatinPhase.mem_star]
  tauto

theorem regular_card (hp : 5 ≤ p) : (regular p).card = p-3 := by
  have h1 : (1 : ZMod p) ∈ LatinPhase.star p := LatinPhase.mem_star.mpr one_ne_zero
  have h2 : (-1 : ZMod p) ∈ (LatinPhase.star p).erase 1 :=
    mem_erase.mpr ⟨(LatinPhase.one_ne_neg_one hp).symm,
      LatinPhase.mem_star.mpr (neg_ne_zero.mpr one_ne_zero)⟩
  rw [regular, card_erase_of_mem h2, card_erase_of_mem h1, LatinPhase.card_star]
  omega

def meanErr (R : Finset (ZMod p)) (g : ZMod p → ZMod p → ℂ) := packet R g / (R.card:ℝ)

theorem bundle (R : Finset (ZMod p)) (hR : ∀ r ∈ R, r ≠ 0)
    (g : ZMod p → ZMod p → ℂ) (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    meanErr R g ≤ mass g / R.card ∧
    meanErr R (fun s t => z s * g s t) ≤ mass g * M / Real.sqrt R.card ∧
    meanErr R (fun s t => z t * g s t) ≤ mass g * M / Real.sqrt R.card := by
  have cv : mass g * (Real.sqrt R.card * M) / (R.card:ℝ) =
      mass g * M / Real.sqrt R.card := by
    by_cases hc : R.card = 0
    · simp [hc]
    have hp : 0 < (R.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
    have ht := Real.sqrt_pos_of_pos hp
    rw [div_eq_div_iff hp.ne' ht.ne']
    calc
      _ = mass g * M * (Real.sqrt R.card)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hp.le]
  exact ⟨div_le_div_of_nonneg_right (pure_bound R g) (by positivity),
    (div_le_div_of_nonneg_right (first_bound R g z hz) (by positivity)).trans_eq cv,
    (div_le_div_of_nonneg_right (second_bound R hR g z hz) (by positivity)).trans_eq cv⟩

theorem complete  (g : ZMod p → ZMod p → ℂ)
    (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    meanErr (LatinPhase.star p) g ≤ mass g / LatinPhase.width p ∧
    meanErr (LatinPhase.star p) (fun s t => z s * g s t) ≤ mass g * M / Real.sqrt (LatinPhase.width p) ∧
    meanErr (LatinPhase.star p) (fun s t => z t * g s t) ≤ mass g * M / Real.sqrt (LatinPhase.width p) := by
  simpa only [LatinPhase.card_star, LatinPhase.width_nat] using
    bundle (LatinPhase.star p) (fun _ h => LatinPhase.mem_star.mp h) g z hz

theorem restricted (hp : 5 ≤ p) (g : ZMod p → ZMod p → ℂ)
    (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    meanErr (regular p) g ≤ mass g / ((p-3:ℕ):ℝ) ∧
    meanErr (regular p) (fun s t => z s * g s t) ≤ mass g * M / Real.sqrt (((p-3:ℕ):ℝ)) ∧
    meanErr (regular p) (fun s t => z t * g s t) ≤ mass g * M / Real.sqrt (((p-3:ℕ):ℝ)) := by
  simpa only [regular_card hp] using
    bundle (regular p) (fun r h => ((regular_mem r).mp h).1) g z hz

end LatinDisc
