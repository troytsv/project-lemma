import UnbalancedData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace Design16.Unbalanced

open Finset
open scoped BigOperators

set_option maxRecDepth 1200

abbrev Block := Finset (Fin 16)

def decode (m : Nat) : Block := univ.filter (fun i => m.testBit i.val)

@[simp] theorem mem_decode (x : Fin 16) (m : Nat) :
    x ∈ decode m ↔ m.testBit x.val = true := by simp [decode]

theorem decode_injOn : Set.InjOn decode {m | m < 65536} := by
  intro m hm n hn e
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · let x : Fin 16 := ⟨i, hi⟩
    have h : m.testBit i = true ↔ n.testBit i = true := by
      simpa only [mem_decode] using (show x ∈ decode m ↔ x ∈ decode n by rw [e])
    cases h₁ : m.testBit i <;> cases h₂ : n.testBit i <;> simp_all
  · have h : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hm h)).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn h)).symm

theorem checked_triple {a b c : Fin 16} (accepted : checkFrom a = true)
    (hab : a < b) (hbc : b < c) : tripleNumerator a b c = 5 * denominator := by
  unfold checkFrom at accepted
  have atB := List.all_eq_true.mp accepted b (List.mem_finRange b)
  simp only [hab, ite_true] at atB
  have atC := List.all_eq_true.mp atB c (List.mem_finRange c)
  simpa [hbc, tripleNumerator] using atC

theorem triple_in_order {T : Block} (hT : T.card = 3) :
    ∃ a b c : Fin 16, a < b ∧ b < c ∧ T = {a, b, c} := by
  rcases List.length_eq_three.mp (by simpa using hT : T.sort.length = 3) with ⟨a, b, c, h⟩
  have hn := T.sort_nodup (· ≤ ·)
  have hs := T.pairwise_sort (· ≤ ·)
  rw [h] at hn hs
  simp at hn hs
  refine ⟨a, b, c, lt_of_le_of_ne hs.1.1 hn.1.1, lt_of_le_of_ne hs.2 hn.2, ?_⟩
  simpa using congrArg List.toFinset h

theorem sum_rows (rs : List Row) (nodup : rs.Nodup) :
    ∑ r ∈ rs.toFinset, r.2 = (rs.map Prod.snd).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
      rw [List.nodup_cons] at nodup
      simp [Finset.sum_insert, nodup.1, ih nodup.2]

def family : Finset Block := rows.toFinset.image (fun r => decode r.1)

def numerator (B : Block) : Nat :=
  ∑ r ∈ rows.toFinset, if decode r.1 = B then r.2 else 0

def weight (B : Block) : ℚ := (numerator B : ℚ) / denominator

theorem numerator_hit (inj : Set.InjOn (fun r : Row => decode r.1) ↑rows.toFinset)
    {r : Row} (hr : r ∈ rows.toFinset) : numerator (decode r.1) = r.2 := by
  unfold numerator
  rw [Finset.sum_eq_single r]
  · simp
  · intro s hs hne
    exact ite_eq_right (fun e => hne (inj hs hr e))
  · simp [hr]

theorem sum_through (inj : Set.InjOn (fun r : Row => decode r.1) ↑rows.toFinset)
    (nodup : rows.Nodup) (a b c : Fin 16) :
    ∑ B ∈ family.filter (fun B => ({a, b, c} : Block) ⊆ B), numerator B =
      tripleNumerator a b c := by
  let picked := through c (through b (through a rows))
  have through_spec (rs : List Row) (r : Row) :
      r ∈ (through c (through b (through a rs))).toFinset ↔
      r ∈ rs.toFinset ∧ ({a, b, c} : Block) ⊆ decode r.1 := by
    simp only [through, List.mem_toFinset, List.mem_filter,
      insert_subset_iff, singleton_subset_iff, mem_decode]
    exact ⟨fun ⟨⟨⟨hr, ha⟩, hb⟩, hc⟩ => ⟨hr, ha, hb, hc⟩,
      fun ⟨hr, ha, hb, hc⟩ => ⟨⟨⟨hr, ha⟩, hb⟩, hc⟩⟩
  have hp (r : Row) := through_spec rows r
  have hs : family.filter (fun B => ({a, b, c} : Block) ⊆ B) =
      picked.toFinset.image (fun r => decode r.1) := by
    ext B
    simp only [family, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hT⟩
      exact ⟨r, (hp r).2 ⟨hr, hT⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, ((hp r).1 hr).1, rfl⟩, ((hp r).1 hr).2⟩
  have hn : picked.Nodup := ((nodup.filter _).filter _).filter _
  rw [hs, Finset.sum_image (fun x hx y hy e => inj ((hp x).1 hx).1 ((hp y).1 hy).1 e)]
  change _ = (picked.map Prod.snd).sum
  rw [← sum_rows picked hn]
  exact Finset.sum_congr rfl (fun r hr => numerator_hit inj ((hp r).1 hr).1)

end Design16.Unbalanced
