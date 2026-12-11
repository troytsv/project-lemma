import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Physical definitions shared by the independent contract statements. -/

namespace OneOverlap020.PhysicalSpecification

open DihedralGroup Finset
open scoped BigOperators

variable {n : ℕ}

def rotationEmbedding (n : ℕ) : ZMod n ↪ DihedralGroup n :=
  ⟨r, fun _ _ h => r.inj h⟩

def reflectionEmbedding (n : ℕ) : ZMod n ↪ DihedralGroup n :=
  ⟨sr, fun _ _ h => sr.inj h⟩

/-- The exponents `i` for which the physical element `r i` belongs to `S`. -/
noncomputable def rotationExponents (S : Finset (DihedralGroup n)) : Finset (ZMod n) := by
  classical exact S.preimage (rotationEmbedding n) (rotationEmbedding n).injective.injOn

/-- The exponents `i` for which the physical element `sr i` belongs to `S`. -/
noncomputable def reflectionExponents (S : Finset (DihedralGroup n)) : Finset (ZMod n) := by
  classical exact S.preimage (reflectionEmbedding n) (reflectionEmbedding n).injective.injOn

@[simp] theorem mem_rotationExponents (S : Finset (DihedralGroup n)) (i : ZMod n) :
    i ∈ rotationExponents S ↔ r i ∈ S := mem_preimage

@[simp] theorem mem_reflectionExponents (S : Finset (DihedralGroup n)) (i : ZMod n) :
    i ∈ reflectionExponents S ↔ sr i ∈ S := mem_preimage

def DifferenceBasis (S : Finset (DihedralGroup n)) : Prop :=
  ∀ g, ∃ x ∈ S, ∃ y ∈ S, x * y⁻¹ = g

def RotationCovered (A B : Finset (ZMod n)) : Prop :=
  ∀ d, (∃ a ∈ A, ∃ a' ∈ A, a - a' = d) ∨ (∃ b ∈ B, ∃ b' ∈ B, b' - b = d)

def ReflectionCovered (A B : Finset (ZMod n)) : Prop :=
  ∀ d, ∃ a ∈ A, ∃ b ∈ B, b - a = d

def HasSplit (S : Finset (DihedralGroup n)) (a b : ℕ) : Prop :=
  ((rotationExponents S).card = a ∧ (reflectionExponents S).card = b) ∨
  ((rotationExponents S).card = b ∧ (reflectionExponents S).card = a)

/-- Number of mixed pairs giving reflection exponent `d`, with rotations listed first. -/
def reflectionRepresentationCount (A B : Finset (ZMod n)) (d : ZMod n) : ℕ :=
  ((A ×ˢ B).filter fun ab => ab.2 - ab.1 = d).card

namespace BranchModel

def modulus (p : ℕ) : ℕ := (p + 1) ^ p - 1

def pairWeight (p i : ℕ) : ℕ := (p + 1)^i + (p + 1)^(p-i)

def boundedWords (cap : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], remaining, seed => if remaining == 0 then [seed] else []
  | weight :: weights, remaining, seed =>
    (List.range (min cap remaining + 1)).flatMap fun digit =>
      boundedWords cap weights (remaining-digit) (seed+digit*weight)

def firstWords (p h a total cap : ℕ) : List ℕ :=
  boundedWords cap ((List.range' 2 (h-1)).map (pairWeight p)) (total-cap)
    (a-2*total+cap*pairWeight p 1)

private def digit (p word i : ℕ) : ℕ := (word / (p + 1)^i) % (p + 1)

private def square (p word d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p, digit p word i * digit p word ((d+p-i) % p)

private def requiredRotationCount (p a b d : ℕ) : ℕ :=
  2 * (p - if d = 0 then 1 else 0) + if d = 0 then a + b + 1 else 0

def matePasses (p a b x y : ℕ) : Bool :=
  digit p y 1 == digit p y (p - 1) &&
  digit p y 2 == digit p y (p - 2) &&
  (List.range p).all (fun i => digit p y i == digit p y ((p-i) % p)) &&
  (∑ i ∈ Finset.range p, digit p y i) == b &&
  (List.range p).all (fun i =>
    let d := (2 * i) % p
    decide (requiredRotationCount p a b d ≤
      square p x d + square p y d + digit p x i + digit p y i))

end BranchModel

/-- Every bounded inverse in each normalized branch fails the quotient-profile test.
This statement uses the finite arithmetic domain and does not depend on any proof module. -/
def FiniteBranchRejection (p h a b : ℕ) : Prop :=
  ∀ total ≤ a / 2, ∀ cap ≤ total, ∀ x ∈ BranchModel.firstWords p h a total cap,
    ∀ y < BranchModel.modulus p, (x : ZMod (BranchModel.modulus p)) * y = 1 →
      BranchModel.matePasses p a b x y = false

end OneOverlap020.PhysicalSpecification
