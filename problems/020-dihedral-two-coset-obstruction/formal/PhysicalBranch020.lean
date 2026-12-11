import BranchPhysical
import PhysicalSpecification020

namespace OneOverlap020.PhysicalSpecification

private theorem boundedWords_eq (cap : ℕ) (weights : List ℕ) (remaining seed : ℕ) :
    BranchModel.boundedWords cap weights remaining seed = Words.words cap weights remaining seed := by
  induction weights generalizing remaining seed with
  | nil => rfl
  | cons w ws ih => simp only [BranchModel.boundedWords, Words.words, ih]

private theorem firstWords_eq (p h a total cap : ℕ) :
    BranchModel.firstWords p h a total cap = Words.branchWords p h a total cap :=
  boundedWords_eq _ _ _ _

private theorem modulus_eq (p : ℕ) : BranchModel.modulus p = Radix.modulus p := rfl

private theorem matePasses_eq (p a b x y : ℕ) :
    BranchModel.matePasses p a b x y = Radix.leafPass p a b x y := rfl

theorem finiteBranchRejection_iff (p h a b : ℕ) :
    FiniteBranchRejection p h a b ↔ BranchesReject p h a b := by
  simp only [FiniteBranchRejection, BranchesReject, firstWords_eq, modulus_eq, matePasses_eq]
  rfl

/-- A certificate rejecting every normalized branch rules out both physical orientations. -/
theorem excludes_sharp_split_of_checked_branches (p s h : ℕ) (prime : p.Prime) (hs : 1 ≤ s)
    (hp : p = s * (s + 1) + 1) (hwidth : p = 2*h+1) (hh : 0 < h)
    (hcert : FiniteBranchRejection p h (p-s) (p+s+1))
    (S : Finset (DihedralGroup (p*p))) (cover : DifferenceBasis S) :
    ¬ HasSplit S (p-s) (p+s+1) := by
  intro split
  have cert := (finiteBranchRejection_iff p h (p-s) (p+s+1)).1 hcert
  exact no_sharp_one_overlap_of_branches p s h prime hs hp hwidth hh cert S cover
    ((legacy_hasSplit S (p-s) (p+s+1)).1 split)

#print axioms excludes_sharp_split_of_checked_branches

end OneOverlap020.PhysicalSpecification
