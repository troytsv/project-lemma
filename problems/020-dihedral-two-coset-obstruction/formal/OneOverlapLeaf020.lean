import OneOverlapRadix020

open scoped BigOperators

namespace OneOverlap020.Radix

def digit (p word i : ℕ) : ℕ := (word / (p + 1) ^ i) % (p + 1)

private def square (p word d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p, digit p word i * digit p word ((d + p - i) % p)

private def required (p aSize bSize d : ℕ) : ℕ :=
  2 * (p - if d = 0 then 1 else 0) + if d = 0 then aSize + bSize + 1 else 0

/-- Arithmetic conditions used to reject a proposed quotient mate. -/
def leafPass (p aSize bSize x y : ℕ) : Bool :=
  digit p y 1 == digit p y (p - 1) &&
  digit p y 2 == digit p y (p - 2) &&
  (List.range p).all (fun i => digit p y i == digit p y ((p - i) % p)) &&
  (∑ i ∈ Finset.range p, digit p y i) == bSize &&
  (List.range p).all (fun h =>
    let d := (2 * h) % p
    decide (required p aSize bSize d ≤
      square p x d + square p y d + digit p x h + digit p y h))

variable {p : ℕ} [NeZero p]

private theorem digit_nat (a : ZMod p → ℕ) (ha : ∀ i, a i ≤ p)
    {i : ℕ} (hi : i < p) : digit p (encode a) i = a i := by
  have h := digit_encode a ha (i : ZMod p)
  rwa [ZMod.val_natCast_of_lt hi] at h

private theorem sum_cast_range (f : ZMod p → ℕ) :
    (∑ i ∈ Finset.range p, f (i : ZMod p)) = ∑ i : ZMod p, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro i
  change f ((i.val : ℕ) : ZMod p) = f (ZMod.finEquiv p i)
  rw [← finEquiv_val i, ZMod.natCast_zmod_val]

omit [NeZero p] in
private theorem cast_complement {i : ℕ} (h : i ≤ p) :
    (((p - i) % p : ℕ) : ZMod p) = -(i : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_sub h, ZMod.natCast_self, zero_sub]

omit [NeZero p] in
private theorem cast_shift {i d : ℕ} (h : i ≤ p) :
    (((d + p - i) % p : ℕ) : ZMod p) = (d : ZMod p) - (i : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem square_encode (a : ZMod p → ℕ) (ha : ∀ i, a i ≤ p) (d : ℕ) :
    square p (encode a) d = ∑ i : ZMod p, a i * a ((d : ZMod p) - i) := by
  rw [square, ← sum_cast_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [digit_nat a ha hi', digit_nat a ha (Nat.mod_lt _ (NeZero.pos p)), cast_shift hi'.le]

/-- Every admissible physical pair passes the finite leaf test. -/
theorem leafPass_of_profiles (hp : 2 < p) (a b : ZMod p → ℕ) (aSize bSize : ℕ)
    (ha : ∀ i, a i ≤ p) (hb : ∀ i, b i ≤ p)
    (hsym : ∀ i, b (-i) = b i) (hmass : ∑ i, b i = bSize)
    (hparity : ∀ h : ZMod p, let d := h + h
      2 * (p - if d = 0 then 1 else 0) + (if d = 0 then aSize + bSize + 1 else 0) ≤
        (∑ i : ZMod p, a i * a (d - i)) + (∑ i : ZMod p, b i * b (d - i)) + a h + b h) :
    leafPass p aSize bSize (encode a) (encode b) = true := by
  have hb_sym (i : ℕ) (hi : i < p) :
      digit p (encode b) i = digit p (encode b) ((p - i) % p) := by
    rw [digit_nat b hb hi, digit_nat b hb (Nat.mod_lt _ (NeZero.pos p)), cast_complement hi.le, hsym]
  have hhead (i : ℕ) (hi : i < p) (hpos : 0 < i) :
      digit p (encode b) i = digit p (encode b) (p - i) := by
    have h := hb_sym i hi
    rwa [Nat.mod_eq_of_lt (by omega)] at h
  have hsum : (∑ i ∈ Finset.range p, digit p (encode b) i) = bSize := by
    rw [← hmass, ← sum_cast_range]
    exact Finset.sum_congr rfl fun i hi => digit_nat b hb (Finset.mem_range.mp hi)
  simp only [leafPass, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨hhead 1 (by omega) (by decide), hhead 2 hp (by decide)⟩, hb_sym⟩, hsum⟩, ?_⟩
  intro h hh
  let d := (2 * h) % p
  have hdlt : d < p := Nat.mod_lt _ (NeZero.pos p)
  have hd : (d : ZMod p) = (h : ZMod p) + (h : ZMod p) := by
    dsimp only [d]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_two, two_mul]
  have hz : d = 0 ↔ ((h : ZMod p) + (h : ZMod p)) = 0 := by
    rw [← hd]
    constructor
    · intro hzero
      rw [hzero, Nat.cast_zero]
    · intro hzero
      have hv := congrArg ZMod.val hzero
      rwa [ZMod.val_natCast_of_lt hdlt, ZMod.val_zero] at hv
  change required p aSize bSize d ≤
    square p (encode a) d + square p (encode b) d + digit p (encode a) h + digit p (encode b) h
  rw [square_encode a ha, square_encode b hb, hd, digit_nat a ha hh, digit_nat b hb hh]
  simpa only [required, hz] using hparity (h : ZMod p)

theorem leafPass_of_checked_inverse (hp : 2 < p) (a b : ZMod p → ℕ)
    (aSize bSize y : ℕ) (ha : ∀ i, a i ≤ p) (hb : ∀ i, b i ≤ p)
    (hsym : ∀ i, b (-i) = b i) (hmass : ∑ i, b i = bSize) (hsmall : bSize < p * p)
    (hmixed : ∀ d : ZMod p, ∑ i : ZMod p, a i * b (d - i) = p + if d = 0 then 1 else 0)
    (hy : (encode a * y) ≡ 1 [MOD modulus p]) (hyRange : y < modulus p)
    (hparity : ∀ h : ZMod p, let d := h + h
      2 * (p - if d = 0 then 1 else 0) + (if d = 0 then aSize + bSize + 1 else 0) ≤
        (∑ i : ZMod p, a i * a (d - i)) + (∑ i : ZMod p, b i * b (d - i)) + a h + b h) :
    leafPass p aSize bSize (encode a) y = true := by
  have hrange := encode_lt_modulus_of_mass b hb (hmass ▸ hsmall)
  rw [← encode_eq_of_inverse a b y (mul_modEq_one a b hmixed) hy hrange hyRange]
  exact leafPass_of_profiles hp a b aSize bSize ha hb hsym hmass hparity

#print axioms leafPass_of_profiles
#print axioms leafPass_of_checked_inverse

end OneOverlap020.Radix
