module

public import Lemma039.LatinSCCover
public import Lemma039.LatinSCScale
public import Lemma039.LatinSCWave

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E] [Nonempty E] {p : ℕ} [Fact p.Prime]

theorem rho_nn (E : Type*) [Fintype E] (p : ℕ) [Fact p.Prime] : 0 ≤ rho E p :=
  div_nonneg (by positivity) (wide p).le

theorem delta_nn (E : Type*) [Fintype E] (p : ℕ) : 0 ≤ delta E p :=
  div_nonneg (mul_nonneg (by norm_num) (root_pos E).le) (Real.sqrt_nonneg _)

def halo (p : ℕ) [Fact p.Prime] (τ : E → E) (a c : E) (x : ℝ) :=
  cover p x (anchors τ a c) (1 / root E ^ 2)

def slit (E : Type*) [Fintype E] (p : ℕ) [Fact p.Prime] (x : ℝ) :=
  cover p x {0} (delta E p)

def budget (E : Type*) [Fintype E] (p : ℕ) : ℝ :=
  p*(2*(2048 * Real.sqrt p / root E)^2 + 2*root E^2*(2048 * Real.sqrt p / root E))

omit [Nonempty E] in
private theorem density_bound (hj : root E ^ 2 ≤ (p:ℝ))
    (A : Finset ℝ) (ha : A.card ≤ 8) (x : ℝ) :
    density (cover p x A (3*(1/root E^2))) ≤ 128/root E^2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 := root_pos E
  have ha' : (A.card:ℝ) ≤ 8 := by exact_mod_cast ha
  rw [density, div_le_iff₀ hp]
  refine (cover_card p x A (show 0 ≤ 3*(1/root E^2) by positivity)).trans
    ((mul_le_mul_of_nonneg_right ha' (by positivity)).trans ?_)
  field_simp
  linarith only [hj]

theorem local_sq (h5 : 5 ≤ p) (hj : root E ^ 2 ≤ (p:ℝ))
    (τ : E → E) (a c : E) (x y : ℝ) :
    (∑ r : ZMod p, (affCount (slit E p y) (halo p τ a c x) r 0)^2) ≤ budget E p := by
  let J := root E
  let A := anchors τ a c
  let U := cover p x A (3*(1/J^2))
  have hJ : 0 < J := root_pos E
  have row : 1 ≤ J := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : 1/J^2 ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ row) |>.trans (by norm_num)
  obtain ⟨W,hW,hw⟩ := widen p x A (by positivity) h1
  have pos : 0 < (W.card:ℝ) := lt_of_lt_of_le (by positivity) hW
  have w : (p:ℝ)/W.card ≤ J^2 := by
    rw [div_le_iff₀ pos, mul_comm]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hW
    exact hW
  have hl : ((slit E p y).card:ℝ) ≤ 16 * J * Real.sqrt p :=
    (band_card p y (delta_nn E p)).trans (strips E h5).2
  have hmu : mean (slit E p y) U ≤ 2048 * Real.sqrt p / J := by
    have hd : 0 ≤ density U := by unfold density; positivity
    refine (mul_le_mul hl (density_bound hj A (anchors_card τ a c) x) hd
      (by positivity)).trans_eq ?_
    change 16 * J * Real.sqrt p * (128/J^2) = _
    field_simp
    ring
  have nn := mean_nonneg (slit E p y) U
  refine (short_shift (slit E p y) (halo p τ a c x) U W (by exact_mod_cast pos) hw).trans ?_
  unfold budget
  change _ ≤ (p:ℝ) * (2*(2048 * Real.sqrt p / J)^2 + 2*J^2*(2048 * Real.sqrt p / J))
  gcongr

end LatinStrict
end
