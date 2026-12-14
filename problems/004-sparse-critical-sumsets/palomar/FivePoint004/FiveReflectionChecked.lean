module

public import FivePoint004.FiveTemplateCore
public import FivePoint004.FiveReflectionData

@[expose] public section

namespace FivePoint

open LinearCertificate ReflectionData

private theorem sharedNegatives_valid : sharedNegatives.all (fun r => decide (NegShape sharedPoints r)) = true := by
  decide +kernel

private theorem sharedOutputs_valid : sharedOutputs.all (fun r => decide (OutShape sharedPoints r)) = true := by
  decide +kernel

private theorem disjointNegatives_valid : disjointNegatives.all (fun r => decide (NegShape disjointPoints r)) = true := by
  decide +kernel

private theorem disjointOutputs_valid : disjointOutputs.all (fun r => decide (OutShape disjointPoints r)) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem sharedCertificate_valid : valid sharedFuel sharedNegatives sharedOutputs [] sharedCertificate = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem disjointCertificate_valid : valid disjointFuel disjointNegatives disjointOutputs [] disjointCertificate = true := by
  decide +kernel

theorem normalizedOne {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (x y : ZMod p)
    (S : Finset (ZMod p))
    (hcard : ({0, 1, 3, x, y} : Finset (ZMod p)).card = 5)
    (hfree : SparseSpec.progressionFree ({0, 1, 3, x, y} : Finset (ZMod p)))
    (hreflect : ∀ a ∈ ({0, 1, 3, x, y} : Finset (ZMod p)),
      ∀ b ∈ ({0, 1, 3, x, y} : Finset (ZMod p)), a ≠ b → a + a - b ∈ S) :
    12 ≤ S.card := by
  rw [← shared_pointSet x y] at hcard hfree hreflect
  exact sound_for_template hp x y sharedPoints S sharedNegatives sharedOutputs
    sharedFuel sharedCertificate hcard hfree hreflect sharedNegatives_valid sharedOutputs_valid
    sharedCertificate_valid

theorem normalizedTwo {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (x y : ZMod p)
    (S : Finset (ZMod p))
    (hcard : ({0, 1, x, x + 2, y} : Finset (ZMod p)).card = 5)
    (hfree : SparseSpec.progressionFree ({0, 1, x, x + 2, y} : Finset (ZMod p)))
    (hreflect : ∀ a ∈ ({0, 1, x, x + 2, y} : Finset (ZMod p)),
      ∀ b ∈ ({0, 1, x, x + 2, y} : Finset (ZMod p)), a ≠ b → a + a - b ∈ S) :
    12 ≤ S.card := by
  rw [← disjoint_pointSet x y] at hcard hfree hreflect
  exact sound_for_template hp x y disjointPoints S disjointNegatives disjointOutputs
    disjointFuel disjointCertificate hcard hfree hreflect disjointNegatives_valid
    disjointOutputs_valid disjointCertificate_valid

end FivePoint

#print axioms FivePoint.normalizedOne
#print axioms FivePoint.normalizedTwo
