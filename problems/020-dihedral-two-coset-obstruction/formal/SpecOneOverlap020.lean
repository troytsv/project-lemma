import PhysicalDefinitions020

namespace SpecOneOverlap020

open OneOverlap020.PhysicalSpecification

def seven : Prop :=
  ∀ S : Finset (DihedralGroup (7 * 7)), DifferenceBasis S → ¬ HasSplit S 5 10

def thirteen : Prop :=
  ∀ S : Finset (DihedralGroup (13 * 13)), DifferenceBasis S → ¬ HasSplit S 10 17

def thirtyOne : Prop :=
  ∀ S : Finset (DihedralGroup (31 * 31)), DifferenceBasis S → ¬ HasSplit S 26 37

def three : Prop :=
  ∀ rotationShort : Bool, ∃ S : Finset (DihedralGroup 9),
    DifferenceBasis S ∧ S.card = 7 ∧
      (rotationExponents S).card = (if rotationShort then 2 else 5) ∧
      (reflectionExponents S).card = (if rotationShort then 5 else 2)

def branchBridge : Prop :=
  ∀ p s h : ℕ, p.Prime → 1 ≤ s → p = s * (s + 1) + 1 → p = 2 * h + 1 → 0 < h →
    FiniteBranchRejection p h (p - s) (p + s + 1) →
    ∀ S : Finset (DihedralGroup (p * p)), DifferenceBasis S → ¬ HasSplit S (p - s) (p + s + 1)

end SpecOneOverlap020
