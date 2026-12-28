module

public import Lemma040.HSLevel

@[expose] public section

namespace Cov.HighSuffix
open Pack Road
set_option autoImplicit false

/-- Optional reduction hints. Both lists are checked against the original
    compressed row. No hint is used as an authority for a price. -/
structure Hint where
  family : List Nat
  prices : List Nat

def inspect (r : Hint) (dst : Option Tree) : Ticket → Bool
  | .price _ w =>
    (r.prices == decode 16 (w >>> 32)) &&
    (decide (r.family.length ≤ 11) && (decide (w < 2^(16*18)) &&
      Heavy.HighSuffix.check r.family r.prices (low w) (denom w)))
  | .branch j c l => approve r.family dst (.branch j c l)

theorem inspect_sound {r : Hint} {dst card} (h : inspect r dst card = true) :
    approve r.family dst card = true := by
  cases card with
  | branch => exact h
  | price j w =>
    obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp h
    have eq : r.prices = decode 16 (w >>> 32) := eq_of_beq e
    rw [eq] at h
    exact h

def shortcut (n : Nat) (src : Tree) (dst : Option Tree) :
    List (List Nat) → List Ticket → List Hint → Bool
  | [], [], [] => true
  | A :: rows, c :: cs, hint :: hints =>
    (A == hint.family) && ((src.find c.key == some hint.family) &&
      ((hint.family.length == n) && (ok hint.family &&
        (inspect hint dst c && shortcut n src dst rows cs hints))))
  | _, _, _ => false

theorem verify {n src dst rows cs hints}
    (h : shortcut n src dst rows cs hints = true) : scan n src dst rows cs = true := by
  induction rows generalizing cs hints with
  | nil =>
    cases cs <;> cases hints <;> simp [shortcut,scan] at *
  | cons A rows ih =>
    cases cs with
    | nil => simp [shortcut] at h
    | cons c cs =>
      cases hints with
      | nil => simp [shortcut] at h
      | cons hint hints =>
        simp only [shortcut, Bool.and_eq_true_iff] at h
        obtain ⟨e, address, nrows, legal, localOK, tail⟩ := h
        have eq : A = hint.family := eq_of_beq e
        subst A
        rw [scan]
        simp only [Bool.and_eq_true_iff]
        exact ⟨address,nrows,legal,inspect_sound localOK,ih tail⟩

end Cov.HighSuffix
