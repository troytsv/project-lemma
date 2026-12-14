module

public import Bala021.Spacing

@[expose] public section

namespace Spectrum
variable {R : Type*} [CommRing R]

def selects (c : R) (t : ℕ) : Prop :=
  ∃ k : ℕ, let A : R := (-4)^k
          (t = 8*k+2 ∧ c = -2*A ∧ 2*A^2+2*A+1 = 0) ∨
          (t = 8*k+6 ∧ c = 2-4*A ∧ 8*A^2-4*A+1 = 0)

theorem fourth {c : R} (hf : c^2-2*c+2 = 0) :
    (c-2)^4 = -4 := by
  linear_combination (c^2-6*c+10)*hf

theorem odd1 {c : R} (hf : c^2-2*c+2 = 0) (k : ℕ) :
    (c-2)^(4*k+1) = (-4)^k*(c-2) := by
  rw [pow_succ,pow_mul,fourth hf]

theorem odd3 {c : R} (hf : c^2-2*c+2 = 0) (k : ℕ) :
    (c-2)^(4*k+3) = (-4)^k*(2*c) := by
  have cube : (c-2)^3 = 2*c := by linear_combination (c-4)*hf
  rw [pow_add,pow_mul,fourth hf,cube]

theorem explicit_iff (c : R) (h2 : IsUnit (2:R)) (t : ℕ) :
    (c^2 - 2*c + 2 = 0 ∧ ∃ u : ℕ, t = 2*u ∧ Odd u ∧ (c-2)^u = 1) ↔ selects c t := by
  constructor
  · rintro ⟨hf,u,ht,⟨j,hj⟩,h⟩
    let k := j / 2
    let A : R := (-4)^k
    refine ⟨k,?_⟩
    rcases show u=4*k+1 ∨ u=4*k+3 by dsimp [k]; omega with he|he
    · rw [he,odd1 hf] at h
      have hc : c = -2*A := by
        change A*(c-2)=1 at h
        linear_combination A*hf - c*h
      left
      refine ⟨by omega,hc,?_⟩
      apply h2.mul_right_eq_zero.mp
      rw [hc] at hf
      change 2*(2*A^2+2*A+1) = 0
      linear_combination hf
    · rw [he,odd3 hf] at h
      have hc : c = 2-4*A := by
        change A*(2*c)=1 at h
        linear_combination 2*A*hf - (c-2)*h
      right
      refine ⟨by omega,hc,?_⟩
      apply h2.mul_right_eq_zero.mp
      rw [hc] at hf
      change 2*(8*A^2-4*A+1) = 0
      linear_combination hf
  · rintro ⟨k,hh⟩
    dsimp only at hh
    rcases hh with ⟨ht,hc,hK⟩|⟨ht,hc,hK⟩
    · subst c
      have hf : (-2*(-4:R)^k)^2-2*(-2*(-4:R)^k)+2=0 := by linear_combination 2*hK
      refine ⟨hf,4*k+1,by omega,⟨2*k,by omega⟩,?_⟩
      rw [odd1 hf]
      linear_combination -hK
    · subst c
      have hf : (2-4*(-4:R)^k)^2-2*(2-4*(-4:R)^k)+2=0 := by linear_combination 2*hK
      refine ⟨hf,4*k+3,by omega,⟨2*k+1,by omega⟩,?_⟩
      rw [odd3 hf]
      linear_combination -hK

theorem fixed [Finite R] [IsLocalRing R] {c : R} (hu : IsUnit c)
    (hn : (-1:R) ≠ 1) (h2 : IsUnit (2:R)) (t m : ℕ) :
    Drop t c m ↔ selects c t :=
  (first_iff hu hn t m).trans (explicit_iff c h2 t)

end Spectrum
