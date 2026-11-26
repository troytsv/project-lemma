import TwentySampleHintTree
import TwentySampleColorTransfer
import Mathlib.Data.List.Forall2

namespace CoverForty.TwentySample.ColorTree

private theorem fromForall₂ {f : α → β → Bool} {xs : List α} {ys : List β}
    (checked : List.Forall₂ (fun x y => f x y = true) xs ys) :
    hintZipCheck f xs ys = true := by
  induction checked with
  | nil => rfl
  | cons h _ ih => exact Bool.and_eq_true_iff.mpr ⟨h,ih⟩

/-- Join one local check to independently checked child subtrees. The relation
preserves the pairing and certifies that both lists have the same length. -/
theorem hintCheck_assemble (reject : List Nat → Nat → Bool) (k : Nat)
    (base pool : List Nat) (colors : List (List Nat)) (children : List (Nat × Tree))
    (tape : Nat) (kids : List Hints)
    (localOK : hintLocal reject k base pool colors (children.map Prod.fst) tape = true)
    (childrenOK : List.Forall₂ (fun p h =>
      hintCheck reject k (p.1 :: base) (hintChildPool colors (children.map Prod.fst) p.1)
        p.2 h = true) children kids) :
    hintCheck reject (k+1) base pool (.node colors children) (.node tape kids) = true :=
  Bool.and_eq_true_iff.mpr ⟨localOK,fromForall₂ childrenOK⟩

theorem emptyPacking_of_hintCheck {reject : List Nat → Nat → Bool}
    (certified : ∀ q w, reject q w = true → rowTest q = false)
    {k : Nat} {base pool : List Nat} {tree : Tree} {hints : Hints}
    (checked : hintCheck reject k base pool tree hints = true) : EmptyPacking k base pool := by
  intro F size sub fits
  exact sparseSound rowTest k base pool tree
    (hintCheck_to_sparse certified k base pool tree hints checked) F size sub fits

private def sampleReject (rows : List Nat) (byte : Nat) : Bool := byte == rows.length
private def sampleLeaf : Tree := .node [] []
private def sampleChildren : List (Nat × Tree) := [(1,sampleLeaf),(2,sampleLeaf)]
private def sampleFirst : Hints := .node 2 []
private def sampleSecond : Hints := .node 0 []

private theorem sampleLeft :
    hintCheck sampleReject 1 [1] (hintChildPool [] (sampleChildren.map Prod.fst) 1)
      sampleLeaf sampleFirst = true := by decide +kernel

private theorem sampleRight :
    hintCheck sampleReject 1 [2] (hintChildPool [] (sampleChildren.map Prod.fst) 2)
      sampleLeaf sampleSecond = true := by decide +kernel

example : hintCheck sampleReject 2 [] [1,2,3] (.node [] sampleChildren)
    (.node 1 [sampleFirst,sampleSecond]) = true :=
  hintCheck_assemble sampleReject 1 [] [1,2,3] [] sampleChildren 1 [sampleFirst,sampleSecond]
    (by decide +kernel) (.cons sampleLeft (.cons sampleRight .nil))

example : hintCheck sampleReject 2 [] [1,2,3] (.node [] sampleChildren)
    (.node 1 [sampleSecond,sampleFirst]) = false := by decide +kernel

#print axioms hintCheck_assemble
#print axioms emptyPacking_of_hintCheck
end CoverForty.TwentySample.ColorTree
