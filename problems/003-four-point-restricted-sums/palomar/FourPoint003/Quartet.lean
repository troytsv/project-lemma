module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace FourPointRestrictedSums

def points {p : Nat} (a b c d : ZMod p) : Finset (ZMod p) := {a, b, c, d}

def images {p : Nat} (a b c d : ZMod p) : Finset (ZMod p) :=
  {2*a-b, 2*a-c, 2*a-d, 2*b-a, 2*b-c, 2*b-d,
   2*c-a, 2*c-b, 2*c-d, 2*d-a, 2*d-b, 2*d-c}

def PointBound : Prop :=
  forall (p : Nat) [Fact p.Prime], 17 <= p ->
    forall (a b c d : ZMod p), (points a b c d).card = 4 ->
      Disjoint (points a b c d) (images a b c d) ->
        8 <= (images a b c d).card

theorem images_eq {p : Nat} {a b c d : ZMod p} (h : (points a b c d).card = 4) :
    (points a b c d).biUnion
      (fun x => ((points a b c d).erase x).image (fun y => 2*x-y)) =
      images a b c d := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    unfold points at h
    simp only [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton] at h
    split at h <;> split at h <;> split at h <;> simp_all
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
    points, images, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem exists_small_quartet {p : Nat} {B : Finset (ZMod p)} (hcard : B.card = 4)
    (hdisjoint : Disjoint B (B.biUnion (fun x => (B.erase x).image (fun y => 2*x-y))))
    (hsmall : (B.biUnion (fun x => (B.erase x).image (fun y => 2*x-y))).card <= 7) :
    ∃ a b c d : ZMod p,
      B = points a b c d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (images a b c d).card <= 7 ∧
      a ∉ images a b c d ∧ b ∉ images a b c d ∧
      c ∉ images a b c d ∧ d ∉ images a b c d := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hB⟩ := Finset.card_eq_four.mp hcard
  change B = points a b c d at hB
  subst B
  rw [images_eq hcard] at hdisjoint hsmall
  have avoid := Finset.disjoint_left.mp hdisjoint
  exact ⟨a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, hsmall,
    avoid (by simp [points]), avoid (by simp [points]),
    avoid (by simp [points]), avoid (by simp [points])⟩

theorem reflectionExpansion (bound : PointBound) (p : Nat) [Fact p.Prime]
    (hp : 17 <= p) (B : Finset (ZMod p)) (hcard : B.card = 4)
    (hdisjoint : Disjoint B (B.biUnion (fun x => (B.erase x).image (fun y => 2*x-y)))) :
    8 <= (B.biUnion (fun x => (B.erase x).image (fun y => 2*x-y))).card := by
  obtain ⟨a, b, c, d, _, _, _, _, _, _, hB⟩ := Finset.card_eq_four.mp hcard
  change B = points a b c d at hB
  subst B
  rw [images_eq hcard] at hdisjoint ⊢
  exact bound p hp a b c d hcard hdisjoint

end FourPointRestrictedSums
