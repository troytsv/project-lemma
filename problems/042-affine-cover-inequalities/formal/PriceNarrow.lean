import PriceDefs

/-! The close triangle estimate. -/
namespace RealPrice

noncomputable def singleFloor (y : ℝ) := 2 + 9*y + 9*y^2/(4*(1-y))

noncomputable def lightFloor (z : ℝ) := 2 + 47*z/4 + z*(47*z-19)/(12*(1-z))

noncomputable def heavyFloor (v : ℝ) := 7/2 + 47*v/4

theorem narrow {y z : ℝ} (hy : 0 < y) (hu : y ≤ 7/36) (hz : z = (1-y)/2) :
    111/4 < singleFloor y + 2*lightFloor z + heavyFloor (1-z) := by
  subst z
  have h₁ : 0 < 1-y := by linarith
  have h₄ : 0 < 1+y := by linarith
  have h₃ : 0 < 275-1380*y := by linarith
  have he : 288*(1-y^2)*(singleFloor y + 2*lightFloor ((1-y)/2) +
      heavyFloor (1-(1-y)/2) - 111/4) = (55*y-6)^2+(275-1380*y)*y^2 := by
    unfold singleFloor lightFloor heavyFloor
    rw [show 1-(1-y)/2 = (1+y)/2 by ring]
    field_simp [h₁.ne', h₄.ne']
    ring
  have hp : 0 < 288*(1-y^2) := by nlinarith only [mul_pos h₁ h₄]
  have hq : 0 < (55*y-6)^2+(275-1380*y)*y^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h₃ (pow_pos hy _))
  rw [← he] at hq
  exact sub_pos.mp (pos_of_mul_pos_right hq hp.le)

end RealPrice
