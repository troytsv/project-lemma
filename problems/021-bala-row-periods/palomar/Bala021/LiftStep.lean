module

public import Bala021.Targets

@[expose] public section

namespace Spectrum

private theorem firstTerm (n : ℕ) (m x : ℤ) :
    ∃ z : ℤ, (1+m*x)^n = 1 + n*m*x + m*m*z := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨n*x^2+z*(1+m*x),by rw [pow_succ,h]; push_cast; ring⟩

theorem up (p : ℕ) {m r : ℤ} (hm : (p:ℤ) ∣ m) (hr : r ≡ 1 [ZMOD m]) :
    r^p ≡ 1 [ZMOD m*p] := by
  obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp hr.symm
  have he : r=1+m*x := by linear_combination hx
  obtain ⟨z,h⟩ := firstTerm p m x
  obtain ⟨v,hv⟩ := hm
  exact (Int.modEq_iff_dvd.mpr ⟨x+v*z,by rw [he,h,hv]; ring⟩).symm

theorem liftRoot {p : ℕ} {m c : ℤ} (hp : Odd p) (hm : (p:ℤ) ∣ m)
    (hf : m ∣ c^2-2*c+2) :
    ∃ b : ℤ, b ≡ c [ZMOD m] ∧ m*p ∣ b^2-2*b+2 := by
  obtain ⟨i,hi⟩ := hp
  let j : ℤ := i
  have hj : (p:ℤ)=2*j+1 := by unfold j; exact_mod_cast hi
  let y := j*(c-1)
  let f := c^2-2*c+2
  have ef : (c-y*f)^2-2*(c-y*f)+2 = f*(p+f*(y^2-2*j)) := by
    rw [hj]; unfold y f; ring
  refine ⟨c-y*f,Int.modEq_iff_dvd.mpr ?_,?_⟩
  · rw [sub_sub_cancel]; exact dvd_mul_of_dvd_right hf _
  · rw [ef]
    exact mul_dvd_mul hf (dvd_add dvd_rfl (dvd_mul_of_dvd_left (hm.trans hf) _))

theorem as_integer {P t : ℕ} {c : ℤ} (h2 : IsUnit (2:ZMod P)) :
    Test P t c ↔ (P:ℤ) ∣ c^2-2*c+2 ∧
       ∃ u, t=2*u ∧ Odd u ∧ (c-2)^u ≡ 1 [ZMOD (P:ℤ)] := by
  rw [test_iff,← explicit_iff _ h2]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

variable {p a t : ℕ} [Fact p.Prime] [NeZero a] {c : ℤ}
theorem liftStep (hp : Odd p) (h : Test (p^a) t c) :
    ∃ b : ℤ, b ≡ c [ZMOD (↑(p^a : ℕ) : ℤ)] ∧ Test (p^(a+1)) (t*p) b := by
  obtain ⟨hf,u,rfl,ho,hr⟩ := (as_integer (two hp).2).mp h
  have hm : (p:ℤ) ∣ (↑(p^a : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (NeZero.ne a)
  obtain ⟨b,hb,hf'⟩ := liftRoot hp hm hf
  refine ⟨b,hb,(as_integer (two hp).2).mpr ?_⟩
  rw [pow_succ, Nat.cast_mul]
  refine ⟨hf',u*p,Nat.mul_assoc _ _ _,ho.mul hp,?_⟩
  rw [pow_mul]
  exact up p hm ((((hb.sub (Int.ModEq.refl 2)).pow u)).trans hr)

end Spectrum
