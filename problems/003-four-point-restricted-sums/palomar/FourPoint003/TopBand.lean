module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace FourPointRestrictedSums

variable {p : ℕ}

def ordinarySum (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  B.biUnion fun b => A.image fun a => a + b

def restrictedSum (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  B.biUnion fun b => (A.erase b).image fun a => a + b

def reflectionSet (B : Finset (ZMod p)) : Finset (ZMod p) :=
  B.biUnion fun b => (B.erase b).image fun c => 2 * b - c

theorem disjoint_reflectionSet_iff (B : Finset (ZMod p)) :
    Disjoint B (reflectionSet B) ↔
      ∀ b ∈ B, ∀ c ∈ B, c ≠ b → 2 * b - c ∉ B := by
  constructor
  · intro hd b hb c hc hcb hm
    exact Finset.disjoint_left.mp hd hm
      (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨c,
        Finset.mem_erase.mpr ⟨hcb, hc⟩, rfl⟩⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hxr
    obtain ⟨b, hb, hxr⟩ := Finset.mem_biUnion.mp hxr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hxr
    exact h b hb c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1 hx

private theorem fourPointReflection [Fact p.Prime] (A B : Finset (ZMod p))
    (hB : B.card = 4) (hCritical : (restrictedSum A B).card = A.card + 2)
    (hRange : A.card + 8 ≤ p + 1) (hTop : (ordinarySum A B).card = p - 1) :
    Disjoint B (reflectionSet B) ∧ (reflectionSet B).card ≤ 7 := by
  let D := ordinarySum A B \ restrictedSum A B
  let C := (A ∩ B).image fun b => b + b
  have hSub : restrictedSum A B ⊆ ordinarySum A B := by
    intro x hx
    obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr
      ⟨a, (Finset.mem_erase.mp ha).2, rfl⟩⟩
  have hDC : D ⊆ C := by
    intro x hx
    obtain ⟨hxO, hxR⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨b, hb, hxO⟩ := Finset.mem_biUnion.mp hxO
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxO
    by_cases hab : a = b
    · subst a
      exact Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨ha, hb⟩, rfl⟩
    · exact False.elim (hxR (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr
        ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, rfl⟩⟩))
  have hD : D.card = p - 1 - (A.card + 2) := by
    change (ordinarySum A B \ restrictedSum A B).card = _
    rw [Finset.card_sdiff_of_subset hSub, hTop, hCritical]
  have hInter : A ∩ B ⊆ B := Finset.inter_subset_right
  have hCard₁ : D.card ≤ C.card := Finset.card_le_card hDC
  have hCard₂ : C.card ≤ (A ∩ B).card := Finset.card_image_le
  have hCard₃ : (A ∩ B).card ≤ B.card := Finset.card_le_card hInter
  have hCD : D = C := Finset.eq_of_subset_of_card_le hDC (by omega)
  have hAB : A ∩ B = B := Finset.eq_of_subset_of_card_le hInter (by omega)
  have hBA : B ⊆ A := by
    intro b hb
    rw [← hAB] at hb
    exact (Finset.mem_inter.mp hb).1
  have hOutside : reflectionSet B ⊆ Aᶜ := by
    intro x hx
    obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hcb, hc⟩ := Finset.mem_erase.mp hc
    apply Finset.mem_compl.mpr
    intro ha
    have hDiag : b + b ∈ D := by
      rw [hCD, show C = (A ∩ B).image (fun b => b + b) from rfl, hAB]
      exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
    have hxEq : 2 * b - c + c = b + b := by ring
    have hxNe : 2 * b - c ≠ c := by
      intro hh
      have hDouble : 2 * (b - c) = 0 := by linear_combination hh
      have hTwo : (2 : ZMod p) ≠ 0 := by
        intro hZero
        have hDvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hZero
        have hLe : p ≤ 2 := Nat.le_of_dvd (by decide) hDvd
        omega
      exact hcb (sub_eq_zero.mp ((mul_eq_zero.mp hDouble).resolve_left hTwo)).symm
    exact (Finset.mem_sdiff.mp hDiag).2 (Finset.mem_biUnion.mpr
      ⟨c, hc, Finset.mem_image.mpr ⟨2 * b - c, Finset.mem_erase.mpr ⟨hxNe, ha⟩, hxEq⟩⟩)
  constructor
  · exact Finset.disjoint_left.mpr fun _ hb hR => (Finset.mem_compl.mp (hOutside hR)) (hBA hb)
  · have hBound := Finset.card_le_card hOutside
    rw [Finset.card_compl, ZMod.card] at hBound
    omega

theorem topBandImpossible [Fact p.Prime]
    (hExpand : 17 ≤ p → ∀ (B : Finset (ZMod p)), B.card = 4 → Disjoint B (reflectionSet B) →
      8 ≤ (reflectionSet B).card) (A B : Finset (ZMod p))
    (hA : 7 ≤ A.card) (hB : B.card = 4)
    (hCritical : (restrictedSum A B).card = A.card + 2) (hRange : A.card + 8 ≤ p + 1) :
    (ordinarySum A B).card ≠ p - 1 := by
  intro hTop
  have hp : 17 ≤ p := by
    have hPrime : p.Prime := Fact.out
    by_contra! hSmall
    have hLarge : 14 ≤ p := by omega
    interval_cases p <;> norm_num at hPrime
  obtain ⟨hDisjoint, hCard⟩ := fourPointReflection A B hB hCritical hRange hTop
  exact (by omega : ¬ (8 ≤ (reflectionSet B).card)) (hExpand hp B hB hDisjoint)

end FourPointRestrictedSums
