module

public import Lemma039.LatinRule

@[expose] public section

open Finset
noncomputable section
namespace LatinCalibration

/-- Three interior nodes on a single interval without cuts. -/
private def nodes (u v : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (v-u) * ((3*f ((5*u+v)/6) + 2*f ((u+v)/2) + 3*f ((u+5*v)/6))/8)
  map_add' f g := by
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private theorem nodes_apply (u v : ℝ) (f : ℝ → ℝ) :
    nodes u v f = (v-u) * ((3*f ((5*u+v)/6) + 2*f ((u+v)/2) + 3*f ((u+5*v)/6))/8) :=
  rfl

/-- Only interior cuts need registration. A split point therefore needs no
    registration on either child interval. -/
private theorem interval_rule (S : Finset ℝ) :
    ∀ u v : ℝ, u < v → ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℝ → ℝ, ∀ B : ℝ, (∀ t, u < t → t < v → |f t| ≤ B) →
        |L f| ≤ (v-u)*B) ∧
      (∀ x : ℝ, (u < x → x < v → x ∈ S) → ∀ a b c,
        L (tail x (poly a b c)) =
          prim a b c v - prim a b c (max u (min x v))) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro u v huv
    by_cases h : ∃ d ∈ S, u < d ∧ d < v
    · obtain ⟨d, hd, hud, hdv⟩ := h
      obtain ⟨A, hA, eA⟩ := ih (S.erase d) (erase_ssubset hd) u d hud
      obtain ⟨B, hB, eB⟩ := ih (S.erase d) (erase_ssubset hd) d v hdv
      refine ⟨A + B, ?_, ?_⟩
      · intro f M hf
        rw [LinearMap.add_apply]
        calc
          |A f + B f| ≤ |A f| + |B f| := abs_add_le _ _
          _ ≤ (d-u)*M + (v-d)*M :=
            add_le_add (hA f M fun t ht ht' => hf t ht (ht'.trans hdv))
              (hB f M fun t ht ht' => hf t (hud.trans ht) ht')
          _ = (v-u)*M := by ring
      · intro x hx a b c
        have left : u < x → x < d → x ∈ S.erase d := fun hu hd' =>
          mem_erase.mpr ⟨hd'.ne, hx hu (hd'.trans hdv)⟩
        have right : d < x → x < v → x ∈ S.erase d := fun hd' hv =>
          mem_erase.mpr ⟨hd'.ne', hx (hud.trans hd') hv⟩
        rw [LinearMap.add_apply, eA x left a b c, eB x right a b c]
        rcases le_total x d with hxd | hdx
        · rw [min_eq_left hxd, min_eq_left (hxd.trans hdv.le), max_eq_left hxd]
          ring
        · rw [min_eq_right hdx, max_eq_right hud.le, max_eq_right (le_min hdx hdv.le),
            max_eq_right (hud.le.trans (le_min hdx hdv.le))]
          ring
    · have l₁ : u < (5*u+v)/6 := by linarith only [huv]
      have l₂ : u < (u+v)/2 := by linarith only [huv]
      have l₃ : u < (u+5*v)/6 := by linarith only [huv]
      have r₁ : (5*u+v)/6 < v := by linarith only [huv]
      have r₂ : (u+v)/2 < v := by linarith only [huv]
      have r₃ : (u+5*v)/6 < v := by linarith only [huv]
      refine ⟨nodes u v, ?_, ?_⟩
      · intro f M hf
        obtain ⟨a₁,b₁⟩ := abs_le.mp (hf _ l₁ r₁)
        obtain ⟨a₂,b₂⟩ := abs_le.mp (hf _ l₂ r₂)
        obtain ⟨a₃,b₃⟩ := abs_le.mp (hf _ l₃ r₃)
        rw [nodes_apply, abs_mul, abs_of_pos (sub_pos.mpr huv)]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr huv.le)
        exact abs_le.mpr ⟨by linarith only [a₁,a₂,a₃], by linarith only [b₁,b₂,b₃]⟩
      · intro x hx a b c
        rw [nodes_apply]
        unfold tail
        rcases le_or_gt x u with hxu | hux
        · rw [ite_eq_left (hxu.trans l₁.le), ite_eq_left (hxu.trans l₂.le), ite_eq_left (hxu.trans l₃.le),
            max_eq_left ((min_le_left x v).trans hxu)]
          unfold poly prim
          ring
        · have hvx : v ≤ x := le_of_not_gt fun hxv => h ⟨x, hx hux hxv, hux, hxv⟩
          rw [ite_eq_right (not_le.mpr (r₁.trans_le hvx)), ite_eq_right (not_le.mpr (r₂.trans_le hvx)),
            ite_eq_right (not_le.mpr (r₃.trans_le hvx)), min_eq_right hvx, max_eq_right huv.le]
          ring

/-- A single open-interval rule integrates every prescribed cut quadratic. -/
theorem rule_exists (S : Finset ℝ) : Nonempty (Rule S) := by
  obtain ⟨L, hL, eL⟩ := interval_rule S 0 1 zero_lt_one
  refine ⟨⟨L, ?_, ?_⟩⟩
  · intro f B hf
    simpa only [sub_zero, one_mul] using hL f B hf
  · intro x hx h0 h1 a b c
    simpa only [min_eq_left h1, max_eq_right h0] using eL x (fun _ _ => hx) a b c

end LatinCalibration
end
