import ChartProof

open Finset

namespace ChartScale

open PrimeChart

def End (r : Form) : Prop :=
  ChartProof.pivot r = 0 ∨ (∃ b ∈ ChartPhys.forbidden, ChartProof.proj r b = (0, 0, 0)) ∨
    21 < (ChartPhys.forms.image (ChartProof.proj r)).card

private theorem scale_injective {k : ℤ} (hk : k ≠ 0) : Function.Injective (scale k) := by
  intro a b h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact mul_left_cancel₀ hk (congrArg (fun z : Form => z.1) h)
  · exact mul_left_cancel₀ hk (congrArg (fun z : Form => z.2.1) h)
  · exact mul_left_cancel₀ hk (congrArg (fun z : Form => z.2.2) h)

private theorem scale_x_zero_iff {k : ℤ} (hk : k ≠ 0) (s : Form) :
    (scale k s).2.1 = 0 ↔ s.2.1 = 0 := by
  change k * s.2.1 = 0 ↔ s.2.1 = 0
  simp [hk]

private theorem pivot_scale {k : ℤ} (hk : k ≠ 0) (s : Form) :
    ChartProof.pivot (scale k s) = k * ChartProof.pivot s := by
  simp only [ChartProof.pivot, scale_x_zero_iff hk]
  split <;> rfl

private theorem proj_scale {k : ℤ} (hk : k ≠ 0) (s a : Form) :
    ChartProof.proj (scale k s) a = scale k (ChartProof.proj s a) := by
  by_cases hs : s.2.1 = 0
  · simp only [ChartProof.proj, scale_x_zero_iff hk, hs, ite_true]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [projectY, sub, scale] <;> ring
  · simp only [ChartProof.proj, scale_x_zero_iff hk, hs, ite_false]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [projectX, sub, scale] <;> ring

theorem lift {k : ℤ} {s : Form} (hk : k ≠ 0) (hs : End s) : End (scale k s) := by
  rcases hs with hzero | ⟨b, hb, he⟩ | hcard
  · exact Or.inl (by rw [pivot_scale hk, hzero, mul_zero])
  · refine Or.inr (Or.inl ⟨b, hb, ?_⟩)
    rw [proj_scale hk, he]
    simp [scale]
  · apply Or.inr
    apply Or.inr
    have hproj : ChartProof.proj (scale k s) = scale k ∘ ChartProof.proj s :=
      funext (proj_scale hk s)
    rwa [hproj, ← image_image, card_image_of_injective _ (scale_injective hk)]

#print axioms ChartScale.lift

end ChartScale
