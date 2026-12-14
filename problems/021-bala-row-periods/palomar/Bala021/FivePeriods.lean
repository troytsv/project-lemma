module

public import Bala021.FiveLift

@[expose] public section

namespace BalaLift
open BalaPilot Finset

/-- On units, a return of the two actual recurrence coefficients at any index
    already forces a return of the two multipliers at zero. -/
theorem coefficients {R : Type*} [CommRing R] {b c : R}
    (hb : IsUnit b) (hc : IsUnit c) (m e : ℕ) :
    (∀ n : ℕ, m < n → b^(n+e)-1 = b^n-1 ∧ weight b c (n+e) = weight b c n) ↔
      ordinary b c ∣ e := by
  rw [ordinary_dvd]
  constructor
  · intro h
    obtain ⟨x,y⟩ := h (m+1) (Nat.lt_succ_self _)
    rw [sub_left_inj, pow_add, (hb.pow (m+1)).mul_eq_left] at x
    have hw : IsUnit (weight b c (m+1)) := (hc.pow _).mul (hb.pow _)
    rw [wshift,x,one_pow,mul_one,hw.mul_eq_left] at y
    exact ⟨x,y⟩
  · rintro ⟨x,y⟩ n _
    rw [wshift,pow_add,x,y,one_pow,mul_one,mul_one,mul_one]
    exact ⟨rfl,rfl⟩

private theorem pair_order {a : ℕ} (ha : 1 ≤ a) (x : ZMod (5^a))
    (hq : x^2-2*x+2 = 0) (hr : orderOf (x-2) = 5^(a-1)) :
    x^(2*5^(a-1)) = -1 ∧ ordinary (x^(2*5^(a-1))) x = 2*5^(a-1) := by
  have hsq : x^2 = (-1)*(x-2)^2 := by linear_combination 2*hq
  have hd : (x-2)^(5^(a-1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hr)
  have ho : Odd ((5:ℕ)^(a-1)) := (by decide : Odd (5:ℕ)).pow
  have hb : x^(2*5^(a-1)) = -1 := by
    rw [pow_mul,hsq,mul_pow,ho.neg_one_pow,← pow_mul, Nat.mul_comm 2,
      pow_mul,hd,one_pow,mul_one]
  refine ⟨hb,?_⟩
  have five : 5 ≤ (5:ℕ)^a := le_self_pow₀ (by decide) (by omega)
  have : Fact (1 < (5:ℕ)^a) := ⟨by omega⟩
  have h2 : orderOf (-1 : ZMod (5^a)) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by omega)]
  have hw : weight (-1) x 2 = (x-2)^2 := by
    rw [weight, Nat.choose_self, pow_one,hsq]
    ring
  have cop : (orderOf (x-2)).Coprime 2 := by
    rw [hr]
    exact (by decide : Nat.Coprime 5 2).pow_left _
  rw [ordinary,hb,h2,hw,cop.orderOf_pow,hr]

/-- Literal integer outputs and the pair of literal recurrence coefficients
    have different exact periods at every power of five, even at late starts. -/
theorem cancellation (a : ℕ) (ha : 1 ≤ a) :
    ∃ c : ℤ, let P : ℕ := 5^a
              let d : ℕ := 5^(a-1)
              let t : ℕ := 2*d
              c ≡ 3 [ZMOD 5] ∧ (P : ℤ) ∣ c^2-2*c+2 ∧ c^t ≡ -1 [ZMOD (P : ℤ)] ∧
              (∀ m e : ℕ, (∀ n : ℕ, m < n →
                (∑ k ∈ range (n+e), c^(k+t*k.choose 2) *
                  ∏ j ∈ Ico (k+1) (n+e), (c^(t*j)-1)) ≡
                (∑ k ∈ range n, c^(k+t*k.choose 2) *
                  ∏ j ∈ Ico (k+1) n, (c^(t*j)-1)) [ZMOD (P : ℤ)]) ↔ d ∣ e) ∧
              (∀ m e : ℕ, (∀ n : ℕ, m < n →
                c^(t*(n+e))-1 ≡ c^(t*n)-1 [ZMOD (P : ℤ)] ∧
                c^((n+e)+t*(n+e).choose 2) ≡ c^(n+t*n.choose 2) [ZMOD (P : ℤ)]) ↔ t ∣ e) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero a := ⟨by omega⟩
  obtain ⟨c,hc,hf,hr⟩ := existence_order a ha
  let P : ℕ := 5^a
  let t : ℕ := 2*5^(a-1)
  let x : ZMod P := c
  have hp : (P : ℤ) ∣ c^2-2*c+2 := by simpa [P] using hf
  have hq : x^2-2*x+2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
    push_cast at h
    exact h
  obtain ⟨hb,hor⟩ := pair_order ha x hq hr
  have ht : t ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  have ub : IsUnit (x^t) := by rw [show x^t = -1 from hb]; exact isUnit_one.neg
  have ux : IsUnit x := (isUnit_pow_iff ht).mp ub
  refine ⟨c,hc,hp,?_,?_,?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact hb
  · intro m e
    change (∀ n, m < n → original t c (n+e) ≡ original t c n [ZMOD (P : ℤ)]) ↔ _
    simp only [← ZMod.intCast_eq_intCast_iff,cast_original]
    change repeats (x^t) x m e ↔ _
    rw [unit_iff ub ux,unitPeriod,ite_eq_left ⟨hb,hq⟩,hr]
  · intro m e
    have height (n : ℕ) : ((c^(n+t*n.choose 2) : ℤ) : ZMod P) = weight (x^t) x n := by
      rw [Int.cast_pow, pow_add, pow_mul]
      rfl
    have mult (n : ℕ) : ((c^(t*n)-1 : ℤ) : ZMod P) = (x^t)^n-1 := by
      rw [Int.cast_sub,Int.cast_pow,Int.cast_one,pow_mul]
    change (∀ n : ℕ, m < n →
      c^(t*(n+e))-1 ≡ c^(t*n)-1 [ZMOD (P : ℤ)] ∧
      c^((n+e)+t*(n+e).choose 2) ≡ c^(n+t*n.choose 2) [ZMOD (P : ℤ)]) ↔ t ∣ e
    simp only [← ZMod.intCast_eq_intCast_iff, height, mult]
    exact (coefficients ub ux m e).trans (by rw [show ordinary (x^t) x = t from hor])

end BalaLift
