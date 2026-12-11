import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace OneOverlap020.Radix

def modulus (p : ℕ) : ℕ := (p + 1) ^ p - 1

def encode {p : ℕ} [NeZero p] (a : ZMod p → ℕ) : ℕ :=
  ∑ i : ZMod p, a i * (p + 1) ^ i.val

private def base (p : ℕ) : ZMod (modulus p) := ((p + 1 : ℕ) : ZMod (modulus p))

private theorem pow_period (p : ℕ) : base p ^ p = 1 := by
  have hp : 0 < (p + 1) ^ p := by positivity
  have hn : (p + 1) ^ p = modulus p + 1 := by unfold modulus; omega
  have h := congrArg (fun n : ℕ => (n : ZMod (modulus p))) hn
  simpa [base] using h

variable {p : ℕ} [NeZero p]

private theorem weight_add (i j : ZMod p) :
    base p ^ (i + j).val = base p ^ i.val * base p ^ j.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ (pow_period p), pow_add]

theorem finEquiv_val (i : Fin p) : (ZMod.finEquiv p i).val = i.val := by
  cases p with
  | zero => exact i.elim0
  | succ p => rfl

private theorem sum_val_powers (q : ℕ) :
    (∑ i : ZMod p, q ^ i.val) = ∑ i ∈ Finset.range p, q ^ i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun i => by
    change q ^ i.val = q ^ (ZMod.finEquiv p i).val
    rw [finEquiv_val]).symm

private theorem constant_encoding :
    (∑ i : ZMod p, p * (p + 1) ^ i.val) = modulus p := by
  rw [← Finset.mul_sum, sum_val_powers]
  have hs := geom_sum_mul_add p p
  rw [mul_comm] at hs
  unfold modulus
  omega

private theorem encoded_mul (a b : ZMod p → ℕ) :
    ((encode a : ℕ) : ZMod (modulus p)) * ((encode b : ℕ) : ZMod (modulus p)) =
      ∑ d : ZMod p, ((∑ i : ZMod p, a i * b (d - i) : ℕ) : ZMod (modulus p)) *
        base p ^ d.val := by
  simp only [encode, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
  intro j
  change (↑(a i) * base p ^ i.val) * (↑(b j) * base p ^ j.val) =
    (↑(a i) * ↑(b (i + j - i))) * base p ^ (i + j).val
  rw [add_sub_cancel_left, weight_add]
  ac_rfl

/-- A quotient profile satisfying the one-overlap equations has an inverse radix encoding. -/
theorem mul_modEq_one (a b : ZMod p → ℕ)
    (h : ∀ d : ZMod p, ∑ i : ZMod p, a i * b (d - i) = p + if d = 0 then 1 else 0) :
    (encode a * encode b) ≡ 1 [MOD modulus p] := by
  have hz : ((encode a * encode b : ℕ) : ZMod (modulus p)) = 1 := by
    rw [Nat.cast_mul, encoded_mul]
    simp_rw [h, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have hc : (∑ d : ZMod p, (p : ZMod (modulus p)) * base p ^ d.val) = 0 := by
      have hg := congrArg (fun n : ℕ => (n : ZMod (modulus p))) (constant_encoding (p := p))
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, base, ZMod.natCast_self] using hg
    rw [hc, zero_add]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hv
  have hone := ZMod.val_natCast (modulus p) 1
  rw [Nat.cast_one] at hone
  exact hv.trans hone

/-- The maximum encoded value occurs only when all profile coefficients equal p. -/
theorem encode_lt_modulus (a : ZMod p → ℕ) (ha : ∀ i, a i ≤ p)
    (hnotMax : ∃ x, a x < p) : encode a < modulus p := by
  rw [← constant_encoding]
  unfold encode
  obtain ⟨x, hx⟩ := hnotMax
  apply Finset.sum_lt_sum
  · exact fun i _ => Nat.mul_le_mul_right _ (ha i)
  · exact ⟨x, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_right hx (by positivity)⟩

theorem encode_lt_modulus_of_mass (a : ZMod p → ℕ) (ha : ∀ i, a i ≤ p)
    (hmass : ∑ i, a i < p * p) : encode a < modulus p := by
  apply encode_lt_modulus a ha
  by_contra! h
  have hle : (∑ _i : ZMod p, p) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id] at hle
  omega

/-- A checked modular inverse less than the modulus must equal the physical mate encoding. -/
theorem encode_eq_of_inverse (a b : ZMod p → ℕ) (candidate : ℕ)
    (hab : (encode a * encode b) ≡ 1 [MOD modulus p])
    (hc : (encode a * candidate) ≡ 1 [MOD modulus p])
    (hb : encode b < modulus p) (hRange : candidate < modulus p) :
    encode b = candidate := by
  have hl := hc.mul_left (encode b)
  have hr := hab.mul_right candidate
  rw [mul_one, mul_left_comm (encode b)] at hl
  rw [one_mul, mul_assoc] at hr
  have h := hl.symm.trans hr
  change encode b % modulus p = candidate % modulus p at h
  exact (Nat.mod_eq_of_lt hb).symm.trans (h.trans (Nat.mod_eq_of_lt hRange))

private theorem digit_fin {q : ℕ} (hq : 0 < q) (n : ℕ) (a : Fin n → ℕ)
    (ha : ∀ i, a i < q) (i : Fin n) :
    ((∑ j : Fin n, a j * q ^ j.val) / q ^ i.val) % q = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    let tail := ∑ j : Fin n, a j.succ * q ^ j.val
    have hsum : (∑ j : Fin (n + 1), a j * q ^ j.val) = a 0 + q * tail := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', tail, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ac_rfl
    rw [hsum]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Nat.add_mod, Nat.mod_eq_of_lt (ha 0)]
    · simp only [Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt (ha 0), zero_add]
      exact ih _ (fun k => ha k.succ) j

/-- Decode an admissible profile at any chosen index. -/
theorem digit_encode (a : ZMod p → ℕ) (ha : ∀ i, a i ≤ p) (i : ZMod p) :
    (encode a / (p + 1) ^ i.val) % (p + 1) = a i := by
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv p).surjective i
  rw [finEquiv_val]
  have hsum : encode a = ∑ k : Fin p, a (ZMod.finEquiv p k) * (p + 1) ^ k.val := by
    unfold encode
    exact (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun k => by
      change a (ZMod.finEquiv p k) * (p + 1) ^ k.val =
        a (ZMod.finEquiv p k) * (p + 1) ^ (ZMod.finEquiv p k).val
      rw [finEquiv_val]).symm
  rw [hsum]
  exact digit_fin (Nat.succ_pos p) p _ (fun k => Nat.lt_succ_of_le (ha _)) j

theorem profile_of_checked_inverse (a b : ZMod p → ℕ) (candidate : ℕ)
    (h : ∀ d : ZMod p, ∑ i : ZMod p, a i * b (d - i) = p + if d = 0 then 1 else 0)
    (hdigits : ∀ i, b i ≤ p) (hmass : ∑ i, b i < p * p)
    (hc : (encode a * candidate) ≡ 1 [MOD modulus p])
    (hRange : candidate < modulus p) (i : ZMod p) :
    b i = (candidate / (p + 1) ^ i.val) % (p + 1) := by
  have he := encode_eq_of_inverse a b candidate (mul_modEq_one a b h) hc
    (encode_lt_modulus_of_mass b hdigits hmass) hRange
  rw [← he, digit_encode b hdigits i]

#print axioms mul_modEq_one
#print axioms profile_of_checked_inverse

end OneOverlap020.Radix
