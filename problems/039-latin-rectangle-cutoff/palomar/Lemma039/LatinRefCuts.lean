module

public import Lemma039.LatinRefRows
public import Lemma039.LatinFold

@[expose] public section

/-! Deterministic distribution at one fixed symbol, in actual row counts.
    Pair primitive phases before replacing representatives by the full star. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinRef
variable {m p : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x : ZMod p}
  {F g : ℝ → ℝ}

def clip (v : ℝ) := max 0 (min v 1)

theorem clip_unit (v : ℝ) : 0 ≤ clip v ∧ clip v ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem clip_step {a b : ℝ} (h : a ≤ b) :
    clip a ≤ clip b ∧ clip b - clip a ≤ b-a := by
  unfold clip
  refine ⟨max_le_max le_rfl (min_le_min h le_rfl),?_⟩
  rcases le_total 1 a with h₁|h₁
  · rw [min_eq_right h₁,min_eq_right (h₁.trans h),sub_self]
    exact sub_nonneg.mpr h
  rw [min_eq_left h₁]
  rcases le_total (min b 1) 0 with h₂|h₂
  · rw [max_eq_left h₂]
    exact le_trans (sub_nonpos.mpr (le_max_left _ _)) (sub_nonneg.mpr h)
  rw [max_eq_right h₂]
  exact sub_le_sub (min_le_left _ _) (le_max_right _ _)

/-- key_star costs four over the nonzero field. Halving after the
whole primitive sum leaves two times the number of phases. -/
theorem interior (hT : Transversal T) (hx : x ∈ T) (a : H m)
    (hq : Quantile F g) {v : ℝ} (lv : 0 ≤ v) (hv : v ≤ 1) :
    |(∑ r ∈ rows m T, hit (g (score (theta r.1 a) (r.2*x))) v) -
      ((rows m T).card:ℝ) * F v| ≤ 2*(B m:ℝ) := by
  have he := pairRows hT hx a (fun t => hit (g t) v)
  have h :
      |∑ b ∈ L m, ((∑ s ∈ LatinPhase.star p, hit (g (score (theta b a) s)) v) -
          width p * F v)| ≤ ∑ _ ∈ L m, (4:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => key_star p hq (theta b a) v lv hv)
  rw [sum_sub_distrib, ← he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_L,
    ← mul_assoc,← hT.row_count m] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem exterior {v : ℝ} (outside : v < 0 ∨ 1 ≤ v)
    (a : H m) (hq : Quantile F g) (T : Finset (ZMod p)) :
    (∑ r ∈ rows m T, hit (g (score (theta r.1 a) (r.2*x))) v) =
      ((rows m T).card:ℝ) * F (clip v) := by
  have hu (r : H m × ZMod p) :
      0 ≤ g (score (theta r.1 a) (r.2*x)) ∧ g (score (theta r.1 a) (r.2*x)) ≤ 1 := by
    have hh : 0 ≤ score (theta r.1 a) (r.2*x) ∧ score (theta r.1 a) (r.2*x) ≤ 1 :=
      folded_bounds _
    exact ⟨(hq.inv _ hh.1 hh.2).1,(hq.inv _ hh.1 hh.2).2.1⟩
  rcases outside with h|h
  · have none (r : H m × ZMod p) : hit (g (score (theta r.1 a) (r.2*x))) v = 0 :=
      ite_eq_right (not_le.mpr (h.trans_le (hu r).1))
    simp only [none, sum_const_zero,clip,max_eq_left ((min_le_left v 1).trans h.le),hq.left,mul_zero]
  · have all (r : H m × ZMod p) : hit (g (score (theta r.1 a) (r.2*x))) v = 1 :=
      ite_eq_left ((hu r).2.trans h)
    simp only [all, sum_const,nsmul_eq_mul,clip,min_eq_right h,max_eq_right zero_le_one,hq.right]

theorem reference_count (hT : Transversal T) (hx : x ∈ T) (a : H m)
    (hq : Quantile F g) (v : ℝ) :
    |(∑ r ∈ rows m T, hit (g (score (theta r.1 a) (r.2*x))) v) -
      ((rows m T).card:ℝ) * F (clip v)| ≤ 2*(B m:ℝ) := by
  by_cases outside : v < 0 ∨ 1 ≤ v
  · rw [exterior (x:=x) outside a hq T,sub_self,abs_zero]
    positivity
  have lv : 0 ≤ v := le_of_not_gt fun h => outside (Or.inl h)
  have hv : v < 1 := lt_of_not_ge fun h => outside (Or.inr h)
  rw [clip,min_eq_left hv.le,max_eq_right lv]
  exact interior hT hx a hq lv hv.le

end LatinRef
end
