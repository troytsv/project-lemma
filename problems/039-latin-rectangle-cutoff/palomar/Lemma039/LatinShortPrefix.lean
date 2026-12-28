module

public import Lemma039.LatinShortIdentity
public import Lemma039.LatinRepairReference

@[expose] public section

/-! Discrepancy is used twice, before and after each retained cell. -/
open LatinGrid Finset
noncomputable section
namespace LatinShort
variable {N n k : ℕ} {D : Finset (Fin N)}

/-- The counts are in units of labels. The cut u = N is allowed. -/
def Prefix (P : Layout k N) (D : Finset (Fin N)) (L : ℝ) : Prop :=
  ∀ (i : Fin k) (u : ℕ), u ≤ N →
    |((D.filter (fun z => (P i z).val < u)).card:ℝ) - (D.card:ℝ)/N*u| ≤ L

theorem cut_before (P : Layout k N) (D : Finset (Fin N)) (i : Fin k) (x : Fin N) :
    (removed P D i x:ℝ) = ((D.filter (fun z => (P i z).val < (P i x).val)).card:ℝ) := by
  unfold removed
  simp only [← Fin.lt_def, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Rat.cast_natCast]

theorem cut_after (P : Layout k N) (e : Enum D n) (i : Fin k) (x : Fin n) :
    (removed P D i (label e x):ℝ) =
      ((D.filter (fun z => (P i z).val < (P i (label e x)).val + 1)).card:ℝ) := by
  rw [cut_before]
  have h : D.filter (fun z => (P i z).val < (P i (label e x)).val) =
      D.filter (fun z => (P i z).val < (P i (label e x)).val + 1) := by
    apply filter_congr
    intro z hz
    have hne : (P i z).val ≠ (P i (label e x)).val := by
      intro he
      exact kept e x (((P i).injective (Fin.ext he)) ▸ hz)
    omega
  rw [h]

/-- The two nested prefixes have the same deleted count. Their exact
difference saves a half cell of the deleted fraction. -/
theorem midpoint_gain (P : Layout k N) (e : Enum D n) {L : ℝ}
    (h : Prefix P D L) (i : Fin k) (x : Fin n) :
    |((shrink P e i x).val:ℝ) + 1/2 - (n:ℝ)/N * ((P i (label e x)).val+1/2)| +
      (D.card:ℝ)/N/2 ≤ L := by
  have a := h i (P i (label e x)).val (P i (label e x)).isLt.le
  have b := h i ((P i (label e x)).val + 1) (P i (label e x)).isLt
  rw [← cut_before] at a
  rw [← cut_after P e i x, Nat.cast_add, Nat.cast_one] at b
  have d := congrArg (Rat.cast (K:=ℝ)) (position P e i x)
  push_cast at d
  have c : (n:ℝ) + D.card = N := by exact_mod_cast sizes e
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (label e x).isLt
  have r : (n:ℝ)/N + (D.card:ℝ)/N = 1 := by rw [← add_div, c, div_self hN.ne']
  have j := congrArg (fun t : ℝ => t * (P i (label e x)).val) r
  rw [d, ← le_sub_iff_add_le]
  apply abs_le.mpr
  constructor <;> linarith only [r, j, (abs_le.mp a).2, (abs_le.mp b).1]

def slack (N n s : ℕ) (L A : ℝ) : ℝ :=
  L - (s:ℝ)/N/2 + (n:ℝ)/N * A

theorem after_midpoint (P : Layout k N) (e : Enum D n)
    (Z : Fin k → Fin N → ℝ) {L A : ℝ} (h : Prefix P D L)
    (nearby : ∀ i x, |((P i x).val:ℝ) + 1/2 - Z i x| ≤ A)
    (i : Fin k) (x : Fin n) :
    |((shrink P e i x).val:ℝ) + 1/2 - (n:ℝ)/N * Z i (label e x)| ≤
      slack N n D.card L A := by
  unfold slack
  have hp := abs_le.mp (le_sub_iff_add_le.mpr (midpoint_gain P e h i x))
  have hz := abs_le.mp (nearby i (label e x))
  have rn : 0 ≤ (n:ℝ)/N := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [hp.1, hp.2, mul_le_mul_of_nonneg_left hz.1 rn,
    mul_le_mul_of_nonneg_left hz.2 rn]

end LatinShort
end
