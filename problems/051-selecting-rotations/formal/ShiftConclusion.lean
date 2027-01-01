import ShiftSurvival
import ShiftObstruction

/-! A full orbit can attain the optimum simultaneously at every loss level. -/
namespace TriplePeriod.RotationCount.Stride

open Module

theorem simultaneous (a c : ℕ) (hc : 0 < c) (fit : c ≤ min (2^a) 3) :
    ∃ U : Submodule Bit (Word (3*2^a)),
      LossProfile U c (2^(a-(c-1))) (3*2^(c-1)) ∧
      ∀ h k : ℕ, (∃ S : Finset (Fin (3*2^a)), S.card ≤ k ∧ Faults.Safe U S h) ↔
        h * (3*2^(c-1)) ≤ min k (3*2^a) := by
  have small := (le_min_iff.mp fit).2
  have le : c-1 ≤ a := by
    have cap := (le_min_iff.mp fit).1
    by_cases ha : a < 2
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp only [pow_zero, pow_one] at cap <;> omega
    · omega
  have len : 3*2^a = 2^(a-(c-1))*(3*2^(c-1)) := by
    rw [Nat.mul_left_comm (2^(a-(c-1))) 3, ← pow_add, Nat.sub_add_cancel le]
  have plan : (c = 1 ∧ 2^(c-1) = 1) ∨ (c = 2 ∧ 2 ≤ 2^(c-1)) ∨
      (c = 3 ∧ 4 ≤ 2^(c-1) ∧ 4 ∣ 2^(c-1)) := by
    rcases (show c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl <;> decide
  obtain ⟨U,profile⟩ := loss_profile len (Nat.pow_pos (by decide)) plan
  refine ⟨U,profile,fun h k => ?_⟩
  have pos : 0 < 3*2^(c-1) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  rw [profile.2.2.2, le_min_iff]
  constructor
  · rintro ⟨hd,cap⟩
    exact ⟨cap, (Nat.mul_le_mul_right _ hd).trans len.ge⟩
  · rintro ⟨cap,room⟩
    exact ⟨Nat.le_of_mul_le_mul_right (room.trans len.le) pos,cap⟩

theorem full_budget (a c h k : ℕ) (hc : 0 < c) (hh : 0 < h) :
    (∃ U : Submodule (ZMod 2) (ZMod (3*2^a) → ZMod 2), ∃ S : Finset (Fin (3*2^a)),
      finrank (ZMod 2) U + c = 3*2^a ∧ S.card ≤ k ∧
      (∀ s t : Fin (3*2^a), s ≠ t → ∃ x : ZMod (3*2^a) → ZMod 2,
        (fun i => x (i + (s.val : ZMod (3*2^a)))) ∈ U ∧
        (fun i => x (i + (t.val : ZMod (3*2^a)))) ∉ U) ∧
      ∀ E : Finset (Fin (3*2^a)), E.card < h → ∀ x : ZMod (3*2^a) → ZMod 2,
        ∃ s ∈ S, s ∉ E ∧ ∃ u ∈ U, ∀ i, x i = u (i - (s.val : ZMod (3*2^a)))) ↔
      c ≤ min (2^a) 3 ∧ h * (3*2^(c-1)) ≤ min k (3*2^a) := by
  constructor
  · rintro ⟨U,S,dim,size,_,survives⟩
    exact (Faults.budget a c h k hc hh).mp ⟨U,S,dim,size,survives⟩
  · rintro ⟨fit,price⟩
    obtain ⟨U,prof,ok⟩ := simultaneous a c hc fit
    obtain ⟨S,size,survive⟩ := (ok h k).mpr price
    exact ⟨U,S,prof.1.1,size,prof.1.2.2.2.2.1,survive⟩

end TriplePeriod.RotationCount.Stride
