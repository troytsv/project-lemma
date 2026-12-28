module

public import Lemma039.LatinDiscDyadic
public import Lemma039.LatinDiscAxes
public import Lemma039.LatinDiscBound

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def rMass (f : ZMod p → ZMod p → ℝ) := mass (fun s t => (f s t : ℂ))

def vTotal (z : ZMod p → ℝ) := ∑ s, |z (s+1) - z s|

theorem rm_nn (f : ZMod p → ZMod p → ℝ) : 0 ≤ rMass f := mass_nonneg _

theorem rm_add (f g : ZMod p → ZMod p → ℝ) :
    rMass (fun s t => f s t + g s t) ≤ rMass f + rMass g := by
  simp only [rMass, Complex.ofReal_add]
  exact mass_add (fun s t => f s t) (fun s t => g s t)

theorem rm_scale (c : ℝ) (f : ZMod p → ZMod p → ℝ) :
    rMass (fun s t => c * f s t) = |c| * rMass f := by
  simp only [rMass, Complex.ofReal_mul, mass_scale, Complex.norm_real, Real.norm_eq_abs]

theorem rm_sub (f g : ZMod p → ZMod p → ℝ) :
    rMass (fun s t => f s t - g s t) ≤ rMass f + rMass g := by
  have h := rm_add f (fun s t => -1 * g s t)
  rw [rm_scale] at h
  simpa only [abs_neg, abs_one, one_mul, neg_mul, sub_eq_add_neg] using h

theorem rm_sum {α : Type*} (S : Finset α) (f : α → ZMod p → ZMod p → ℝ) :
    rMass (fun s t => ∑ i ∈ S, f i s t) ≤ ∑ i ∈ S, rMass (f i) := by
  simp only [rMass, Complex.ofReal_sum]
  exact mass_sum S (fun i s t => (f i s t : ℂ))

theorem rm_mul (f g : ZMod p → ZMod p → ℝ) {A B : ℝ}
    (hf : rMass f ≤ A) (hg : rMass g ≤ B) :
    rMass (fun s t => f s t * g s t) ≤ A*B := by
  simp only [rMass, Complex.ofReal_mul]
  exact (mass_mul (fun s t => f s t) (fun s t => g s t)).trans
    (mul_le_mul hf hg (rm_nn _) ((rm_nn f).trans hf))

theorem rm_one (p : ℕ) [Fact p.Prime] :
    rMass (fun _ _ : ZMod p => (1:ℝ)) = 1 := by
  have h : (fun _ _ : ZMod p => ((1:ℝ):ℂ)) = mode 0 0 := by
    funext s t
    rw [mode, zero_mul, zero_mul, add_zero, AddChar.map_zero_eq_one, Complex.ofReal_one]
  rw [rMass, h, mass_atom]

theorem rm_form (z : ZMod p → ℝ) {M V : ℝ} (hz : ∀ s, |z s| ≤ M)
    (hv : vTotal z ≤ V) (a b : ZMod p) :
    rMass (fun s t => z (a*s+b*t)) ≤ levels p * (M+V) := by
  refine (mass_form (fun s => (z s : ℂ)) a b).trans (bv _ ?_ ?_)
  · intro s
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hz s
  · simpa only [tv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, vTotal] using hv

theorem rm_left (z : ZMod p → ℝ) {M V : ℝ} (hz : ∀ s, |z s| ≤ M)
    (hv : vTotal z ≤ V) : rMass (fun s _ => z s) ≤ levels p * (M+V) := by
  simpa only [one_mul, zero_mul, add_zero] using rm_form z hz hv 1 0

theorem rm_right (z : ZMod p → ℝ) {M V : ℝ} (hz : ∀ s, |z s| ≤ M)
    (hv : vTotal z ≤ V) : rMass (fun _ t => z t) ≤ levels p * (M+V) := by
  simpa only [one_mul, zero_mul, zero_add] using rm_form z hz hv 0 1

def total (R : Finset (ZMod p)) (f : ZMod p → ZMod p → ℝ) :=
  ∑ r ∈ R, |allDiff r f|

theorem total_eq (R : Finset (ZMod p)) (f : ZMod p → ZMod p → ℝ) :
    total R f = packet R (fun s t => (f s t : ℂ)) := by
  unfold total packet
  apply sum_congr rfl
  intro r _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, err, allDiff]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]

theorem total_le (R : Finset (ZMod p)) (f : ZMod p → ZMod p → ℝ) :
    total R f ≤ rMass f := (total_eq R f).trans_le (pure_bound R _)

theorem total_left (R : Finset (ZMod p)) (f : ZMod p → ZMod p → ℝ)
    (z : ZMod p → ℝ) {M : ℝ} (hz : ∀ s, |z s| ≤ M) :
    total R (fun s t => z s * f s t) ≤ rMass f * (Real.sqrt R.card * M) := by
  rw [total_eq, rMass]
  simp only [Complex.ofReal_mul]
  exact first_bound R _ (fun s => (z s : ℂ))
    (by intro s; simpa only [Complex.norm_real, Real.norm_eq_abs] using hz s)

theorem total_right (R : Finset (ZMod p)) (hR : ∀ r ∈ R, r ≠ 0)
    (f : ZMod p → ZMod p → ℝ) (z : ZMod p → ℝ) {M : ℝ} (hz : ∀ s, |z s| ≤ M) :
    total R (fun s t => z t * f s t) ≤ rMass f * (Real.sqrt R.card * M) := by
  rw [total_eq, rMass]
  simp only [Complex.ofReal_mul]
  exact second_bound R hR _ (fun s => (z s : ℂ))
    (by intro s; simpa only [Complex.norm_real, Real.norm_eq_abs] using hz s)

theorem total_add (R : Finset (ZMod p)) (f g : ZMod p → ZMod p → ℝ) :
    total R (fun s t => f s t + g s t) ≤ total R f + total R g := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  simp only [allDiff, sum_add_distrib, add_div, add_sub_add_comm]
  exact abs_add_le _ _

theorem total_sub (R : Finset (ZMod p)) (f g : ZMod p → ZMod p → ℝ) :
    total R (fun s t => f s t - g s t) ≤ total R f + total R g := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r _
  simp only [allDiff, sum_sub_distrib, sub_div]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

end LatinDisc
