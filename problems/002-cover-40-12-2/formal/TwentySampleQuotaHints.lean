import TwentySampleQuotaTree
import TwentySampleHintTree
import TwentySampleHintTransfer
import Mathlib.Data.List.Forall2

namespace CoverForty.TwentySample.QuotaTree
open ColorTree

def hintLocal (reject : List Nat → Nat → Bool) (k : Nat) (base pool : List Nat)
    (axis : Option Nat) (dirty : List Nat) (colors : List (List Nat)) (roots : List Nat)
    (tape : Nat) : Bool :=
  dirtyValid base dirty axis && decide (colors.length + room base axis ≤ k) &&
    ColorTree.hintLocal reject k base pool colors (roots ++ dirty) tape

def hintCheck (reject : List Nat → Nat → Bool) :
    Nat → List Nat → List Nat → Tree → Hints → Bool
  | 0, _, _, _, _ => false
  | k+1, base, pool, .node axis dirty colors children, .node tape kids =>
    let roots := children.map Prod.fst
    hintLocal reject k base pool axis dirty colors roots tape &&
      hintZipCheck (fun p h => hintCheck reject k (p.1 :: base)
        (childPool colors roots dirty p.1) p.2 h) children kids

private theorem hintZip_left {f : α → β → Bool} {xs : List α} {ys : List β}
    (checked : hintZipCheck f xs ys = true) :
    ∀ x ∈ xs, ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      change false = true at checked
      contradiction
    | cons y ys =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, head⟩
      · exact ih tail a ha

theorem hintCheck_to_sparse {reject : List Nat → Nat → Bool}
    (certified : ∀ q w, reject q w = true → rowTest q = false)
    (k : Nat) (base pool : List Nat) (tree : Tree) (hints : Hints)
    (checked : hintCheck reject k base pool tree hints = true) :
    sparseCheck k base pool tree = true := by
  induction k generalizing base pool tree hints with
  | zero => simp [hintCheck] at checked
  | succ k ih =>
    obtain ⟨axis, dirty, colors, children⟩ := tree
    obtain ⟨tape, kids⟩ := hints
    obtain ⟨localOK, childrenOK⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨validBound, told⟩ := Bool.and_eq_true_iff.mp localOK
    obtain ⟨valid, tight⟩ := Bool.and_eq_true_iff.mp validBound
    obtain ⟨cover, clash⟩ := ColorTree.hintLocal_sound certified told
    have subtrees := List.all_eq_true.mpr (fun p hp => by
      obtain ⟨h, passed⟩ := hintZip_left childrenOK p hp
      exact ih _ _ _ _ passed)
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid, tight⟩, cover⟩, clash⟩,
        subtrees⟩

private theorem fromForall₂ {f : α → β → Bool} {xs : List α} {ys : List β}
    (checked : List.Forall₂ (fun x y => f x y = true) xs ys) : hintZipCheck f xs ys = true := by
  induction checked with
  | nil => rfl
  | cons h _ ih => exact Bool.and_eq_true_iff.mpr ⟨h, ih⟩

theorem hintCheck_assemble (reject : List Nat → Nat → Bool) (k : Nat) (base pool : List Nat)
    (axis : Option Nat) (dirty : List Nat) (colors : List (List Nat))
    (children : List (Nat × Tree)) (tape : Nat) (kids : List Hints)
    (localOK : hintLocal reject k base pool axis dirty colors (children.map Prod.fst) tape = true)
    (childrenOK : List.Forall₂ (fun p h => hintCheck reject k (p.1 :: base)
      (childPool colors (children.map Prod.fst) dirty p.1) p.2 h = true) children kids) :
    hintCheck reject (k+1) base pool (.node axis dirty colors children) (.node tape kids) = true :=
  Bool.and_eq_true_iff.mpr ⟨localOK, fromForall₂ childrenOK⟩

theorem empty_of_hints {k : Nat} {base pool : List Nat} {tree : Tree} {hints : Hints}
    (checked : hintCheck rejectAt k base pool tree hints = true) : EmptyPacking k base pool :=
  sparseSound k base pool tree (hintCheck_to_sparse rejectAt_sound k base pool tree hints checked)

#print axioms hintCheck_assemble
#print axioms empty_of_hints
end CoverForty.TwentySample.QuotaTree
