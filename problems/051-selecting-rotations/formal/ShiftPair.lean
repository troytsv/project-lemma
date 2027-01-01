import ShiftSeed

/-! A two-check space for every length 3q with q ≥ 2. No coprimality is needed. -/
namespace TriplePeriod.RotationCount.Stride

open Module
noncomputable section

variable {n q : ℕ}

/-- One reading and its shift convention, shared by both constructions. -/
def chord (n d s : ℕ) : Word n →ₗ[Bit] Bit :=
  LinearMap.proj (R := Bit) (φ := fun _ : ZMod n => Bit) (s : ZMod n) +
    LinearMap.proj (R := Bit) (φ := fun _ : ZMod n => Bit) ((s + d : ℕ) : ZMod n)

theorem value (d s : ℕ) (x : Word n) : chord n d s x = x s + x ((s+d : ℕ) : ZMod n) := rfl

theorem read_shift (d a s : ℕ) (x : Word n) :
    chord n d a (move s x) = chord n d (s + a) x := by
  rw [value, value, move_at, move_at, ← Nat.cast_add, ← Nat.cast_add,
    Nat.add_comm a s, Nat.add_comm (a+d) s, ← Nat.add_assoc]

/-- The three readings are even. -/
private theorem cycle (len : n = 3 * q) (x : Word n) (s : ℕ) :
    chord n q (s+q+q) x = chord n q s x + chord n q (s+q) x := by
  rw [value, value, value, show s+q+q+q = s+n by omega, Nat.cast_add s n,
    ZMod.natCast_self, add_zero]
  exact (show ∀ a b c : Bit, c + a = a + b + (b + c) by decide) _ _ _

/-- At a zero, compare the next phase with the next physical position. -/
def pairMap (n q : ℕ) : Word n →ₗ[Bit] Bit × Bit :=
  (chord n q 0).prod (chord n q q + chord n q 1)

private theorem atPair (x : Word n) (q s : ℕ) :
    pairMap n q (move s x) = (chord n q s x, chord n q (s+q) x + chord n q (s+1) x) := by
  change (chord n q 0 (move s x), chord n q q (move s x) + chord n q 1 (move s x)) = _
  rw [read_shift, read_shift, read_shift, Nat.add_zero]

private theorem pairCover (len : n = 3 * q) :
    Covers (LinearMap.ker (pairMap n q)) := by
  intro x
  let y := fun i => chord n q i x
  have zero (s : ℕ) : ∃ i : ℕ, i ≤ 2 ∧ y (s + i*q) = 0 := by
    rcases bit_cases (y s) with a | a
    · exact ⟨0, by decide, by rw [Nat.zero_mul, Nat.add_zero, a]⟩
    rcases bit_cases (y (s+q)) with b | b
    · exact ⟨1, by decide, by rw [Nat.one_mul, b]⟩
    refine ⟨2, by decide, ?_⟩
    have step : y (s+q+q) = y s + y (s+q) := cycle len x s
    rw [show s+2*q = s+q+q by omega, step, a, b, bit_self]
  by_contra fail
  have bad (s : ℕ) (hs : y s = 0) : y (s+q) ≠ y (s+1) := by
    intro eq
    apply fail
    refine ⟨s, LinearMap.mem_ker.mpr ?_⟩
    rw [atPair]
    change (y s, y (s+q) + y (s+1)) = (0, 0)
    rw [hs, eq, bit_self]
  have nextOne (s : ℕ) (hs : y s = 0) : y (s+q) = 1 := by
    apply (bit_cases _).resolve_left
    intro ha
    have hb : y (s+q+q) = 0 := by
      have step : y (s+q+q) = y s + y (s+q) := cycle len x s
      rw [step, hs, ha, zero_add]
    have hc : y (s+q+q+q) = 0 := by
      have step : y (s+q+q+q) = y (s+q) + y (s+q+q) := cycle len x (s+q)
      rw [step, ha, hb, zero_add]
    obtain ⟨i, hi, hz⟩ := zero (s+1)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [Nat.zero_mul, Nat.add_zero] at hz
      exact bad s hs (ha.trans hz.symm)
    · rw [show s+1+1*q = s+q+1 by omega] at hz
      exact bad (s+q) ha (hb.trans hz.symm)
    · rw [show s+1+2*q = s+q+q+1 by omega] at hz
      exact bad (s+q+q) hb (hc.trans hz.symm)
  obtain ⟨i, _, start⟩ := zero 0
  let s := 0 + i*q
  have advance (j : ℕ) : y (s+j) = 0 := by
    induction j with
    | zero => exact start
    | succ j ih =>
      apply (bit_cases _).resolve_right
      intro ne
      exact bad (s+j) ih ((nextOne (s+j) ih).trans ne.symm)
  exact zero_ne_one ((advance q).symm.trans (nextOne s start))

private def arc (n q : ℕ) : Word n := fun i => if 2*q ≤ i.val then 1 else 0

private theorem pattern (len : n = 3 * q) (s : ℕ) (lt : s < n) :
    chord n q s (arc n q) = if s < q then 0 else 1 := by
  have first (t : ℕ) (ht : t < q) : chord n q t (arc n q) = 0 := by
    rw [value]
    unfold arc
    rw [ZMod.val_natCast_of_lt (show t < n by omega),
      ZMod.val_natCast_of_lt (show t+q < n by omega),
      ite_eq_right (show ¬2*q ≤ t by omega), ite_eq_right (show ¬2*q ≤ t+q by omega), zero_add]
  have mid (t : ℕ) (ht : t < q) : chord n q (t+q) (arc n q) = 1 := by
    rw [value]
    unfold arc
    rw [ZMod.val_natCast_of_lt (show t+q < n by omega),
      ZMod.val_natCast_of_lt (show t+q+q < n by omega),
      ite_eq_right (show ¬2*q ≤ t+q by omega), ite_eq_left (show 2*q ≤ t+q+q by omega), zero_add]
  split
  · exact first s (by omega)
  · by_cases small : s < 2*q
    · have he := mid (s-q) (by omega)
      rwa [show s-q+q = s by omega] at he
    · let t := s-q-q
      have ht : t < q := by dsimp only [t]; omega
      have swap : t+q+q = s := by dsimp only [t]; omega
      rw [← swap, cycle len, first t ht, mid t ht, zero_add]

theorem pair_essential (len : n = 3 * q) (hq : 0 < q) :
    Essential (LinearMap.ker (pairMap n q)) := by
  refine ⟨pairCover len, arc n q, ⟨q-1, by omega⟩, ?_⟩
  intro t
  rw [LinearMap.mem_ker, atPair, pattern len t.val t.isLt]
  constructor
  · intro eq
    have a := congrArg Prod.fst eq
    change (if t.val < q then (0 : Bit) else 1) = 0 at a
    have small : t.val < q := by
      by_contra bad
      rw [ite_eq_right bad] at a
      exact one_ne_zero a
    have b := congrArg Prod.snd eq
    change chord n q (t.val+q) (arc n q) + chord n q (t.val+1) (arc n q) = 0 at b
    rw [pattern len (t.val+q) (by omega), pattern len (t.val+1) (by omega),
      ite_eq_right (show ¬t.val+q < q by omega)] at b
    by_cases stop : t.val+1 < q
    · rw [ite_eq_left stop, add_zero] at b
      exact False.elim (one_ne_zero b)
    · exact Fin.ext (show t.val = q-1 by omega)
  · intro ht
    have he : t.val = q-1 := congrArg (fun z : Fin n => z.val) ht
    change (_, _) = ((0 : Bit), (0 : Bit))
    rw [ite_eq_left (show t.val < q by omega), pattern len (t.val+q) (by omega),
      pattern len (t.val+1) (by omega), ite_eq_right (show ¬t.val+q < q by omega),
      ite_eq_right (show ¬t.val+1 < q by omega), bit_self]

theorem pair_rank [NeZero n] (len : n = 3 * q) (hq : 2 ≤ q) :
    finrank Bit (LinearMap.ker (pairMap n q)) + 2 = n := by
  let : Field Bit := Field.ofIsUnitOrEqZero (fun b => by
    rcases bit_cases b with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  have sur : Function.Surjective (pairMap n q) := by
    rintro ⟨a,b⟩
    let x : Word n := fun i => if i.val = 0 then a else if i.val = 2*q then b else 0
    refine ⟨x, ?_⟩
    have pos (i : ℕ) (hi : i < n) : x (i : ZMod n) =
        if i = 0 then a else if i = 2*q then b else 0 := by
      dsimp only [x]
      rw [ZMod.val_natCast_of_lt hi]
    change (chord n q 0 x, chord n q q x + chord n q 1 x) = (a,b)
    rw [value, value, value, Nat.zero_add, pos 0 (by omega), pos q (by omega),
      pos (q+q) (by omega), pos 1 (by omega), pos (1+q) (by omega)]
    rw [ite_eq_left (rfl : 0 = (0 : ℕ))]
    simp only [ite_eq_right (show q ≠ 0 by omega),
      ite_eq_right (show q ≠ 2*q by omega), ite_eq_right (show q+q ≠ 0 by omega),
      ite_eq_left (show q+q = 2*q by omega), ite_eq_right (show 1 ≠ (0 : ℕ) by decide),
      ite_eq_right (show 1 ≠ 2*q by omega), ite_eq_right (show 1+q ≠ 0 by omega),
      ite_eq_right (show 1+q ≠ 2*q by omega), add_zero, zero_add]
  have rank := (pairMap n q).finrank_range_add_finrank_ker
  have big : finrank Bit (Word n) = n := (finrank_pi Bit).trans (ZMod.card n)
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_prod, CommSemiring.finrank_self, big] at rank
  omega

end
end TriplePeriod.RotationCount.Stride
