import ShiftTriple
import ShiftSlices

/-! The stride can be prescribed in advance. The same subspace works for
every selected set in the equivalence. -/
namespace TriplePeriod.RotationCount.Stride

open Module
variable {n h q c : ℕ}

theorem two [NeZero n] [NeZero h] (e : n = h * (3*q)) (hq : 2 ≤ q) :
    Profile (space n h (LinearMap.ker (pairMap (3*q) q))) 2 h (3*q) := by
  have : NeZero (3*q) := ⟨by omega⟩
  exact realize e (by omega) (pair_essential (q := q) rfl (by omega)) (pair_rank rfl hq)

theorem one [NeZero n] [NeZero h] (e : n = h * 3) :
    Profile (space n h (LinearMap.ker (chord 3 1 0))) 1 h 3 := by
  have eq : LinearMap.ker (pairMap 3 1) = LinearMap.ker (chord 3 1 0) := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (chord 3 1 0 x, chord 3 1 1 x + chord 3 1 1 x) =
      ((0 : Bit), (0 : Bit)) ↔ chord 3 1 0 x = 0
    rw [bit_self]
    exact ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]⟩
  have ess : Essential (LinearMap.ker (chord 3 1 0)) := eq ▸
    (pair_essential (n := 3) (q := 1) rfl (by decide))
  refine realize e (by decide) ess ?_
  let : Field Bit := Field.ofIsUnitOrEqZero (fun b => by
    rcases bit_cases b with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  have onto : Function.Surjective (chord 3 1 0) := by
    intro a
    refine ⟨a • spike 3 0, ?_⟩
    have testOne : chord 3 1 0 (spike 3 0) = 1 := by
      rw [value]
      decide
    rw [map_smul, testOne, smul_eq_mul, mul_one]
  have rank := (chord 3 1 0).finrank_range_add_finrank_ker
  have big : finrank Bit (Word 3) = 3 := (finrank_pi Bit).trans (ZMod.card 3)
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, CommSemiring.finrank_self, big] at rank
  omega

namespace Parity

theorem three [NeZero n] [NeZero h] (e : n = h * (3*q)) (hq : 4 ≤ q) (four : 4 ∣ q) :
    ∃ d : ℕ, d%6 = 2 ∧ (∃ w : ℕ, 3*q ∣ (2*w+1)*d) ∧
      Profile (space n h (LinearMap.ker (tripleMap (3*q) (q/2) d))) 3 h (3*q) := by
  have : NeZero (3*q) := ⟨by omega⟩
  obtain ⟨d, hd, oddOrder⟩ := jump (3*q) (by omega)
  have len : 3*q = 6*(q/2) := by omega
  have hr : (q/2)%2 = 0 := by omega
  have hp : 2 ≤ q/2 := by omega
  exact ⟨d, hd, oddOrder, realize e (by omega) (triple_essential len hr hp hd oddOrder)
    (triple_rank len hr hp hd)⟩

end Parity

theorem prescribed (e : n = h * (3*q)) (hh : 0 < h)
    (plan : (c = 1 ∧ q = 1) ∨ (c = 2 ∧ 2 ≤ q) ∨ (c = 3 ∧ 4 ≤ q ∧ 4 ∣ q)) :
    ∃ U : Submodule Bit (Word n), Profile U c h (3*q) := by
  have hq : 0 < q := by omega
  have hs : NeZero h := ⟨by omega⟩
  have ns : NeZero n := by
    constructor
    have hn : 0 < h*(3*q) := Nat.mul_pos hh (by omega)
    omega
  rcases plan with ⟨rfl, rfl⟩ | ⟨rfl, b⟩ | ⟨rfl, b, four⟩
  · rw [Nat.mul_one] at e ⊢
    exact ⟨_, one e⟩
  · exact ⟨_, two e b⟩
  · obtain ⟨_, _, _, prof⟩ := Parity.three e b four
    exact ⟨_, prof⟩

/-- In particular take any dyadic short length allowed by the budget, for two
or three checks. No primitivity, consecutive interval or generic word assumption. -/
theorem tower (a b c : ℕ) (small : c = 2 ∨ c = 3) (fit : c-1 ≤ b) (le : b ≤ a) :
    ∃ U : Submodule Bit (Word (3*2^a)), Profile U c (2^(a-b)) (3*2^b) := by
  have e : 3*2^a = 2^(a-b)*(3*2^b) := by
    rw [Nat.mul_left_comm (2^(a-b)) 3, ← pow_add, Nat.sub_add_cancel le]
  apply prescribed e (Nat.pow_pos (by decide))
  have p (i : ℕ) (h : i ≤ b) : (2 : ℕ)^i ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  rcases small with rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl, p 1 fit⟩)
  · refine Or.inr (Or.inr ⟨rfl, p 2 fit, 2^(b-2), ?_⟩)
    change 2^b = (2:ℕ)^2 * 2^(b-2)
    rw [← pow_add, Nat.add_sub_of_le (show 2 ≤ b from fit)]

/-- Literal form with no definitions of either the cover or the test.
The rank, cost, exact selected sets and distinctness are simultaneous. -/
theorem literal (e : n = h * (3*q)) (hh : 0 < h)
    (plan : (c = 1 ∧ q = 1) ∨ (c = 2 ∧ 2 ≤ q) ∨ (c = 3 ∧ 4 ≤ q ∧ 4 ∣ q)) :
    ∃ U : Submodule (ZMod 2) (ZMod n → ZMod 2),
      Module.finrank (ZMod 2) U + c = n ∧
      (∀ S : Finset (Fin n),
        (∀ x : ZMod n → ZMod 2, ∃ s ∈ S, ∃ u ∈ U, ∀ j : ZMod n,
          x j = u (j - (s.val : ZMod n))) ↔
        ∃ r : Fin h, ∀ s : Fin n, s.val % h = r.val → s ∈ S) ∧
      (∃ S : Finset (Fin n),
        (∀ x : ZMod n → ZMod 2, ∃ s ∈ S, ∃ u ∈ U, ∀ j : ZMod n,
          x j = u (j - (s.val : ZMod n))) ∧ S.card = 3*q) ∧
      (∀ S : Finset (Fin n),
        (∀ x : ZMod n → ZMod 2, ∃ s ∈ S, ∃ u ∈ U, ∀ j : ZMod n,
          x j = u (j - (s.val : ZMod n))) → 3*q ≤ S.card) ∧
      ∀ a b : Fin n, a ≠ b → ∃ x : ZMod n → ZMod 2,
        (fun i : ZMod n => x (i + (a.val : ZMod n))) ∈ U ∧
        (fun i : ZMod n => x (i + (b.val : ZMod n))) ∉ U := by
  obtain ⟨U, rank, sel, att, low, sep, _⟩ := prescribed e hh plan
  exact ⟨U, rank, sel, att, low, sep⟩

end TriplePeriod.RotationCount.Stride
