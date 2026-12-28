module

public import Lemma040.MDTest

@[expose] public section

namespace Cov.HighSuffix
set_option autoImplicit false

/-- A zero copies the next root literally. A positive word prices the whole
    root in its given order, with the denominator in the low 16 bits. -/
def rootCheck : List (List Nat) → List Nat → List (List Nat) → Bool
  | [], [], [] => true
  | A :: rows, 0 :: words, B :: keep =>
    (A == B) && rootCheck rows words keep
  | A :: rows, (w+1) :: words, keep =>
    decide (w+1 < 2^(16*(A.length+1))) &&
      (MinDual.test 11 1968 A (Pack.low (w+1)) (Pack.decode A.length ((w+1) >>> 16)) &&
        rootCheck rows words keep)
  | _, _, _ => false

inductive Flow : List (List Nat) → List Nat → List (List Nat) → Prop where
  | nil : Flow [] [] []
  | retain {A : List Nat} {rows keep : List (List Nat)} {words : List Nat} :
      Flow rows words keep → Flow (A :: rows) (0 :: words) (A :: keep)
  | direct {A : List Nat} {w : Nat} {rows keep : List (List Nat)} {words : List Nat} :
      w+1 < 2^(16*(A.length+1)) →
      MinDual.Cert 11 1968 A (Pack.low (w+1)) (Pack.decode A.length ((w+1) >>> 16)) →
      Flow rows words keep → Flow (A :: rows) ((w+1) :: words) keep

variable {rows : List (List Nat)} {words : List Nat} {keep : List (List Nat)}

theorem checkedRoots (h : rootCheck rows words keep = true) : Flow rows words keep := by
  induction rows generalizing words keep with
  | nil =>
    cases words <;> cases keep <;> simp [rootCheck] at h
    exact .nil
  | cons A rows ih =>
    cases words with
    | nil => simp [rootCheck] at h
    | cons w words =>
      cases w with
      | zero =>
        cases keep with
        | nil => simp [rootCheck] at h
        | cons B keep =>
          simp only [rootCheck, Bool.and_eq_true_iff] at h
          have e : A = B := eq_of_beq h.1
          subst B
          exact .retain (ih (words := words) (keep := keep) h.2)
      | succ w =>
        simp only [rootCheck, Bool.and_eq_true_iff, decide_eq_true_eq, MinDual.test_iff] at h
        exact .direct h.1 h.2.1 (ih (words := words) (keep := keep) h.2.2)

theorem Flow.append {rs : List (List Nat)} {ws : List Nat} {ks : List (List Nat)}
    (left : Flow rows words keep) (right : Flow rs ws ks) :
    Flow (rows ++ rs) (words ++ ws) (keep ++ ks) := by
  induction left with
  | nil => exact right
  | retain _ ih => exact .retain ih
  | direct bound cert _ ih => exact .direct bound cert ih

theorem Flow.gives (h : Flow rows words keep) :
    ∀ A ∈ rows, (∃ d u, MinDual.Cert 11 1968 A d u) ∨ A ∈ keep := by
  induction h with
  | nil => simp
  | retain _ ih =>
    intro A ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact .inr (.head _)
    rcases ih A hm with cert | hk
    · exact .inl cert
    exact .inr (.tail _ hk)
  | direct _ cert _ ih =>
    intro A ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact .inl ⟨_, _, cert⟩
    exact ih A hm

end Cov.HighSuffix
