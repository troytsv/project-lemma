module

public import Lemma040.Route
public import Lemma040.ALColumnPhysical

@[expose] public section

namespace Heavy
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

/-- A physical exclusion is equality of the entire subset of labels.
Supersets still owe their own price. -/
theorem paidBits_physical (req exc p : List Nat) (d5 cut : Nat) (exceptions : List Nat)
    (len : p.length = 16) (hs : p.sum < half) (h5 : d5 ≤ half) (hc : cut ≤ half)
    (ok : paidBits req exc p d5 cut exceptions = true)
    (S : Finset Nat) (sub : S ⊆ Finset.range 16)
    (hits : ∀ a ∈ req, (S ∩ cells a).Nonempty) (allowed : ∀ a ∈ exc, S ≠ cells a) :
    (5 ≤ S.card → d5 ≤ ∑ i ∈ S, p[i]?.getD 0) ∧
    (S.card = 4 → (∀ a ∈ exceptions, S ≠ cells a) → cut ≤ ∑ i ∈ S, p[i]?.getD 0) := by
  obtain ⟨x,hx,rfl⟩ := represent S sub
  have h := paidBits_sound req exc p d5 cut exceptions len hs h5 hc ok x hx
    (fun a ha => (intersects_iff x a).mpr (hits a ha)) (fun he => allowed x he rfl)
  simp only [count_card x, cost_sum p len x] at h
  exact ⟨h.1,fun sz outside => h.2 sz (fun he => outside x he rfl)⟩

end Heavy
