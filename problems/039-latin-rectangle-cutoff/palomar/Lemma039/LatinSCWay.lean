module

public import Lemma039.LatinSCLocal

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinStrict

def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem flag_one {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
theorem flag_zero {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_le {P : Prop} {d : ℝ} (h : 0 ≤ d) (a : P → 1 ≤ d) : flag P ≤ d := by
  unfold flag
  split
  · exact a ‹P›
  · exact h

variable {p : ℕ} [Fact p.Prime]

theorem inject_sum {α β : Type*} [Fintype β] (T : Finset α) {g : α → β}
    (hg : Function.Injective g) (f : β → ℝ) (hn : ∀ b, 0 ≤ f b) :
    (∑ y ∈ T, f (g y)) ≤ ∑ u, f u := by
  classical
  rw [← sum_image hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hn a)

theorem slope_all {x : ZMod p} (hx : x ≠ 0) {s : ZMod p → ZMod p}
    (hs : Function.Injective s) : Function.Injective (fun y => x / s y) := by
  intro y w h
  simp only [div_eq_mul_inv] at h
  exact hs (inv_injective (mul_left_cancel₀ hx h))

/-- Cost for one nonconstant sign. A zero multiplier is charged separately. -/
def way (D K V : Finset (ZMod p)) (x h j : ZMod p) :=
  if h = 0 then (0:ℝ) else
    flag (j*h ∈ D) + flag (j*h ∈ K ∧ j*x ∈ V)

theorem way_nn (D K V : Finset (ZMod p)) (x h j : ZMod p) :
    0 ≤ way D K V x h j := by
  unfold way
  split
  · exact le_rfl
  · exact add_nonneg (flag_nn _) (flag_nn _)

theorem way_one {D K V : Finset (ZMod p)} {x h j : ZMod p} (nh : h ≠ 0)
    (hit : j*h ∈ D ∨ j*h ∈ K ∧ j*x ∈ V) : 1 ≤ way D K V x h j := by
  rw [way, ite_eq_right nh]
  rcases hit with g|g
  · rw [flag_one g]; exact le_add_of_nonneg_right (flag_nn _)
  · rw [flag_one g]; exact le_add_of_nonneg_left (flag_nn _)

/-- Reindex the two strips using the same multiplier. -/
theorem way_sum (D K V T : Finset (ZMod p)) (x h : ZMod p) :
    (∑ j ∈ T, way D K V x h j) ≤ D.card + affCount K V (x/h) 0 := by
  by_cases nh : h = 0
  · simp only [way,nh,ite_true,sum_const_zero]
    exact add_nonneg (Nat.cast_nonneg _) (aff_nonneg _ _ _ _)
  let f (s : ZMod p) := (if s ∈ D then (1:ℝ) else 0) +
    (if s ∈ K then (if (x/h)*s+0 ∈ V then (1:ℝ) else 0) else 0)
  have fn (s : ZMod p) : 0 ≤ f s := by unfold f; split_ifs <;> norm_num
  have em (j : ZMod p) : way D K V x h j = f (j*h) := by
    have e : (x/h)*(j*h) = j*x := by field_simp
    simp only [way,nh,ite_false,flag,f,e,add_zero]
    split_ifs <;> first | rfl | tauto
  calc
    _ = ∑ j ∈ T, f (j*h) := sum_congr rfl fun j _ => em j
    _ ≤ ∑ s, f s := inject_sum T (g := fun j => j*h) (fun _ _ hh => mul_right_cancel₀ nh hh) f fn
    _ = _ := by
      have hD : univ.filter (fun x => x ∈ D) = D := by ext; simp
      have hK : univ.filter (fun x => x ∈ K) = K := by ext; simp
      simp only [f, sum_add_distrib, ← sum_filter, hD, hK, affCount, sum_const, nsmul_eq_mul,
        mul_one]

end LatinStrict
end
