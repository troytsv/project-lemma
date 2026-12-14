module

public import Bala021.Global

@[expose] public section

namespace BalaLift

/-- One polynomial update multiplies the error by c²+1. -/
theorem roots (n : ℕ) :
    ∃ c : ℤ, (∃ z : ℤ, c = 8 + 25*z) ∧ (5:ℤ)^(n+1) ∣ c^2-2*c+2 := by
  induction n with
  | zero => exact ⟨8, ⟨0, by decide⟩, 10, by decide⟩
  | succ n ih =>
    obtain ⟨c,⟨z,hz⟩,hd⟩ := ih
    refine ⟨c+(c^2-2*c+2), ⟨z+(2+14*z+25*z^2), by rw [hz]; ring⟩, ?_⟩
    have h5 : (5:ℤ) ∣ c^2+1 := ⟨13+80*z+125*z^2, by rw [hz]; ring⟩
    rw [pow_succ (5:ℤ) (n+1), show (c+(c^2-2*c+2))^2-2*(c+(c^2-2*c+2))+2 =
      (c^2-2*c+2)*(c^2+1) by ring]
    exact mul_dvd_mul hd h5

private theorem fifth (x : ℤ) :
    (1+5*x)^5 = 1+25*x*(1+5*(2*x+10*x^2+25*x^3+25*x^4)) := by ring

theorem fifth_digit (z : ℤ) (n : ℕ) :
    ∃ u : ℤ, (6+25*z)^(5^n) = 1+5^(n+1)*(1+5*u) := by
  induction n with
  | zero => exact ⟨z, by ring⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    let x : ℤ := 5^n*(1+5*u)
    let y := 2*x+10*x^2+25*x^3+25*x^4
    refine ⟨u+y+5*u*y, ?_⟩
    rw [pow_succ (5:ℕ) n, pow_mul, hu, show (5:ℤ)^(n+1)*(1+5*u) = 5*x by
      unfold x; ring, fifth]
    change 1+25*x*(1+5*y) = _
    unfold x
    ring

theorem ratio_order (z : ℤ) (n : ℕ) :
    orderOf (((6+25*z : ℤ) : ZMod (5^(n+1)))) = 5^n := by
  have cast (x : ℤ) (a k : ℕ) :
      (x : ZMod (5^a)) ^ k = 1 ↔ (5 : ℤ)^a ∣ x^k-1 := by
    rw [← sub_eq_zero, ← Int.cast_pow, ← Int.cast_one, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have top : (((6+25*z : ℤ) : ZMod (5^(n+1)))) ^ (5^n) = 1 := by
    rw [cast]
    obtain ⟨u,hu⟩ := fifth_digit z n
    exact ⟨1+5*u, by rw [hu]; ring⟩
  cases n with
  | zero =>
    rw [pow_zero, orderOf_eq_one_iff]
    simpa only [pow_zero, pow_one] using top
  | succ n =>
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply orderOf_eq_prime_pow _ top
    rw [cast]
    obtain ⟨u,hu⟩ := fifth_digit z n
    rw [hu, add_sub_cancel_left, pow_succ (5:ℤ) (n+1),
      mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (5:ℤ) ≠ 0))]
    omega

theorem existence_order (a : ℕ) (ha : 1 ≤ a) :
    ∃ c : ℤ, c ≡ 3 [ZMOD 5] ∧ (5:ℤ)^a ∣ c^2-2*c+2 ∧
      orderOf ((c : ZMod (5^a))-2) = 5^(a-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨c,⟨z,hz⟩,hd⟩ := roots n
  refine ⟨c, ?_,hd,?_⟩
  · rw [Int.modEq_iff_dvd,hz]
    exact ⟨-1-5*z, by ring⟩
  · rw [hz, show (((8+25*z : ℤ) : ZMod (5^(n+1))))-2 = ((6+25*z : ℤ) : ZMod (5^(n+1))) by
      push_cast; ring]
    exact ratio_order z n

end BalaLift
