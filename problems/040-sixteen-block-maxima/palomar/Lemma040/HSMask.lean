module

public import Lemma040.Route

@[expose] public section

namespace Heavy.HighSuffix
open Column
set_option autoImplicit false

theorem paidBits_sound (req exc p : List Nat) (d5 cut : Nat) (exceptions : List Nat)
    (len : p.length = 16) (hs : p.sum < half) (h5 : d5 ≤ half) (hc : cut ≤ half)
    (ok : paidBits req exc p d5 cut exceptions = true)
    (x : Nat) (hx : x < 2^16) (hits : ∀ a ∈ req, intersects x a) (allowed : x ∉ exc) :
    (5 ≤ count x → d5 ≤ cost p x) ∧
    (count x = 4 → x ∉ exceptions → cut ≤ cost p x) := by
  have e : Ninth.baseFour req &&& (Ninth.marks exc |||
      ((wanted [] &&& flags p d5) |||
        ((Ninth.baseFour [] ^^^ wanted []) &&& fourPaid p cut exceptions))) =
      Ninth.baseFour req := eq_of_beq ok
  have point (sz : 4 ≤ count x) :
      ((wanted []).testBit (index x) = true ∧ d5 ≤ cost p x) ∨
      ((Ninth.baseFour [] ^^^ wanted []).testBit (index x) = true ∧
        (fourPaid p cut exceptions).testBit (index x) = true) := by
    have top := (Ninth.baseFour_bit req x hx).mpr ⟨sz,hits⟩
    have h := congrArg (fun w => Nat.testBit w (index x)) e
    simp only [Nat.testBit_and, top, Bool.true_and, Nat.testBit_or, Bool.or_eq_true,
      Bool.and_eq_true, Ninth.marks_bit, flag p d5 x len hx hs h5] at h
    exact h.resolve_left allowed
  constructor
  · intro large
    have ge : 4 ≤ count x := by omega
    rcases point ge with pay | ⟨clash,_⟩
    · exact pay.2
    · have a := (Ninth.baseFour_bit [] x hx).mpr ⟨ge,by simp⟩
      have b := (target [] x hx).mpr ⟨large,by simp⟩
      rw [Nat.testBit_xor, a, b] at clash
      exact absurd clash (by decide)
  · intro four outside
    by_cases zero : cut = 0
    · rw [zero]
      exact Nat.zero_le _
    rcases point (Nat.le_of_eq four.symm) with pay | ⟨_,test⟩
    · have := ((target [] x hx).mp pay.1).1
      omega
    · rw [fourPaid, ite_eq_right zero, Nat.testBit_or, Bool.or_eq_true,
        flag p cut x len hx hs hc, Ninth.marks_bit] at test
      exact test.resolve_right outside

end Heavy.HighSuffix
