module

public import Deletion019.PhysicalDeletion

@[expose] public section

open Finset Modular019
open scoped BigOperators

namespace Score27

variable {K : Type*} [CommRing K] [DecidableEq K]

def reflectPair (q : K × K) : K := 2 * q.1 - q.2

def fiber (A : Finset K) (r : K) : Finset (K × K) :=
  A.offDiag.filter fun q => reflectPair q = r

private def survivingDeletions (A : Finset K) (r : K) : Finset K :=
  A.filter fun z => r ∈ offReflections (A.erase z)

private theorem mem_fiber_of_erase {A : Finset K} {z r : K} {q : K × K}
    (hq : q ∈ (A.erase z).offDiag) (hr : reflectPair q = r) : q ∈ fiber A r := by
  obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.mp hq
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_of_mem_erase h₁, mem_of_mem_erase h₂, hne⟩, hr⟩

private theorem fiber_pos {A : Finset K} {r : K} (hr : r ∈ offReflections A) :
    0 < (fiber A r).card := by
  obtain ⟨q, hq, he⟩ := mem_image.mp hr
  exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, he⟩⟩

private theorem surviving_le {A : Finset K} {r : K} :
    (survivingDeletions A r).card ≤ A.card := card_filter_le _ _

private theorem surviving_bound {A : Finset K} (hc : A.card = 6) {r : K}
    (hr : r ∈ offReflections A) :
    (survivingDeletions A r).card ≤ 2 * (fiber A r).card + 2 := by
  by_cases hone : (fiber A r).card = 1
  · obtain ⟨q, hq, hre⟩ := mem_image.mp hr
    have hqf : q ∈ fiber A r := mem_filter.mpr ⟨hq, hre⟩
    obtain ⟨hqa, hqb, hqne⟩ := mem_offDiag.mp hq
    have hs : survivingDeletions A r ⊆ (A.erase q.1).erase q.2 := by
      intro z hz
      obtain ⟨hzA, hz'⟩ := mem_filter.mp hz
      obtain ⟨p, hp, hpr⟩ := mem_image.mp hz'
      have eq := card_le_one.mp hone.le p (mem_fiber_of_erase hp hpr) q hqf
      subst p
      obtain ⟨hp₁, hp₂, _⟩ := mem_offDiag.mp hp
      exact mem_erase.mpr ⟨(mem_erase.mp hp₂).1.symm,
        mem_erase.mpr ⟨(mem_erase.mp hp₁).1.symm, hzA⟩⟩
    have hle := card_le_card hs
    rw [card_erase_of_mem (mem_erase.mpr ⟨hqne.symm, hqb⟩), card_erase_of_mem hqa, hc] at hle
    omega
  · have hle := surviving_le (A := A) (r := r)
    have hpos := fiber_pos hr
    omega

private theorem sum_surviving (A : Finset K) :
    (∑ z ∈ A, (offReflections (A.erase z)).card) =
      ∑ r ∈ offReflections A, (survivingDeletions A r).card := by
  calc
    _ = ∑ z ∈ A, ∑ r ∈ offReflections A,
        if r ∈ offReflections (A.erase z) then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro z _
          exact card_eq_sum_ite (offReflections_mono (erase_subset z A))
    _ = ∑ r ∈ offReflections A, ∑ z ∈ A,
        if r ∈ offReflections (A.erase z) then (1 : ℕ) else 0 := by rw [sum_comm]
    _ = _ := by simp only [sum_boole, Nat.cast_id, survivingDeletions]

private theorem term_eq {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hs : ∑ x ∈ s, f x = ∑ x ∈ s, g x)
    {a : α} (ha : a ∈ s) : f a = g a := by
  by_contra hne
  exact (ne_of_lt (sum_lt_sum hle ⟨a, ha, lt_of_le_of_ne (hle a ha) hne⟩)) hs

private theorem sum_fiber {A : Finset K} (hc : A.card = 6) :
    (∑ r ∈ offReflections A, (fiber A r).card) = 30 := by
  change (∑ r ∈ A.offDiag.image reflectPair, (fiber A r).card) = 30
  unfold fiber
  rw [← card_eq_sum_card_image reflectPair A.offDiag, offDiag_card, hc]

private theorem saturation {A : Finset K} (hc : A.card = 6) (hf : ProgressionFree A)
    (h : (reflections A).card ≤ 27) (hdel : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card) :
    (reflections A).card = 27 ∧ (∀ z ∈ A, (reflections (A.erase z)).card = 22) ∧
      ∀ r ∈ offReflections A, (survivingDeletions A r).card = 2 * (fiber A r).card + 2 := by
  have htotal := sum_fiber hc
  have hconst : (∑ z ∈ A, (17 : ℕ)) = 102 := by simp [hc]
  have hpoint (z : K) (hz : z ∈ A) : 17 ≤ (offReflections (A.erase z)).card := by
    have h' := hdel z hz
    rw [card_reflections_eq_card_add_offReflections (progressionFree_mono (erase_subset z A) hf),
      card_erase_of_mem hz, hc] at h'
    omega
  have hlo : 102 ≤ ∑ z ∈ A, (offReflections (A.erase z)).card :=
    hconst ▸ sum_le_sum hpoint
  have hterm := sum_le_sum (fun r hr => surviving_bound hc (r := r) hr)
  have hsumRight : (∑ r ∈ offReflections A, (2 * (fiber A r).card + 2)) =
      60 + (offReflections A).card * 2 := by
    rw [sum_add_distrib, ← mul_sum, htotal]
    simp
  have hrefl := card_reflections_eq_card_add_offReflections hf
  rw [hc] at hrefl
  have hsum := sum_surviving A
  have hoff : (offReflections A).card = 21 := by omega
  have hsaturate : (∑ z ∈ A, (offReflections (A.erase z)).card) = 102 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro z hz
    have heq := term_eq hpoint (hconst.trans hsaturate.symm) hz
    rw [card_reflections_eq_card_add_offReflections (progressionFree_mono (erase_subset z A) hf),
      card_erase_of_mem hz, hc, ← heq]
  · exact fun r hr => term_eq (fun s hs => surviving_bound hc hs) (by omega) hr

/-- If every deletion scores at least 22, the score-27 bound forces equality throughout. -/
theorem physical_equality (A : Finset K) (hc : A.card = 6)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b)
    (h : ((A ×ˢ A).image fun q => 2 * q.1 - q.2).card ≤ 27)
    (hdel : ∀ z ∈ A, 22 ≤ (((A.erase z) ×ˢ (A.erase z)).image fun q => 2 * q.1 - q.2).card) :
    ((A ×ˢ A).image fun q => 2 * q.1 - q.2).card = 27 ∧
    ∀ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image fun q => 2 * q.1 - q.2).card = 22 :=
  ⟨(saturation hc hf h hdel).1, (saturation hc hf h hdel).2.1⟩

private theorem disjoint_of_two {A : Finset K} {r : K} {q s : K × K}
    (hk : (fiber A r).card = 2) (hsurvive : survivingDeletions A r = A)
    (hq : q ∈ fiber A r) (hs : s ∈ fiber A r) (hne : q ≠ s) :
    Disjoint ({q.1, q.2} : Finset K) {s.1, s.2} := by
  have hpair : ({q, s} : Finset (K × K)) = fiber A r := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hq
      · exact hs
    · rw [hk, card_pair hne]
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨h₁, h₂, _⟩ := mem_offDiag.mp (mem_filter.mp hq).1
  have hzA : z ∈ A := by
    rcases (show z = q.1 ∨ z = q.2 by simpa using hz) with rfl | rfl
    · exact h₁
    · exact h₂
  have hsurv : z ∈ survivingDeletions A r := hsurvive.symm ▸ hzA
  obtain ⟨u, hu, he⟩ := mem_image.mp (mem_filter.mp hsurv).2
  obtain ⟨hu₁, hu₂, _⟩ := mem_offDiag.mp hu
  have hnot : z ∉ ({u.1, u.2} : Finset K) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(mem_erase.mp hu₁).1.symm, (mem_erase.mp hu₂).1.symm⟩
  have hu' := mem_fiber_of_erase hu he
  rw [← hpair, mem_insert, mem_singleton] at hu'
  rcases hu' with rfl | rfl
  · exact hnot hz
  · exact hnot hz'

/-- Every off-diagonal fibre is a singleton or consists of two disjoint ordered pairs. -/
theorem fiber_structure {A : Finset K} (hc : A.card = 6) (hf : ProgressionFree A)
    (h : (reflections A).card ≤ 27) (hdel : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card)
    {r : K} (hr : r ∈ offReflections A) :
    (fiber A r).card = 1 ∨ (fiber A r).card = 2 ∧
      ∀ q ∈ fiber A r, ∀ s ∈ fiber A r, q ≠ s →
        Disjoint ({q.1, q.2} : Finset K) {s.1, s.2} := by
  have heq := (saturation hc hf h hdel).2.2 r hr
  have hpos := fiber_pos hr
  have hle := surviving_le (A := A) (r := r)
  by_cases h₁ : (fiber A r).card = 1
  · exact Or.inl h₁
  have h₂ : (fiber A r).card = 2 := by omega
  have hsurvive : survivingDeletions A r = A := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change A.card ≤ (survivingDeletions A r).card
    omega
  exact Or.inr ⟨h₂, fun _ hq _ hs hne => disjoint_of_two h₂ hsurvive hq hs hne⟩

/-- Saturation forces twelve singleton fibres and nine double fibres. -/
theorem fiber_counts {A : Finset K} (hc : A.card = 6) (hf : ProgressionFree A)
    (h : (reflections A).card ≤ 27) (hdel : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card) :
    ((offReflections A).filter (fun r => (fiber A r).card = 1)).card = 12 ∧
    ((offReflections A).filter (fun r => (fiber A r).card = 2)).card = 9 := by
  have hscore := (saturation hc hf h hdel).1
  rw [card_reflections_eq_card_add_offReflections hf, hc] at hscore
  have hsize (r : K) (hr : r ∈ offReflections A) :
      (fiber A r).card = 1 ∨ (fiber A r).card = 2 :=
    (fiber_structure hc hf h hdel hr).imp_right And.left
  have hsum : (∑ r ∈ offReflections A, (fiber A r).card) = (offReflections A).card +
      ((offReflections A).filter (fun r => (fiber A r).card = 2)).card := by
    calc
      _ = ∑ r ∈ offReflections A, (1 + if (fiber A r).card = 2 then 1 else 0) := by
        apply sum_congr rfl
        intro r hr
        rcases hsize r hr with h₁ | h₂ <;> simp [*]
      _ = _ := by simp [sum_add_distrib, sum_boole]
  have hpartition := card_filter_add_card_filter_not (s := offReflections A)
    (fun r => (fiber A r).card = 2)
  have hsingle : (offReflections A).filter (fun r => (fiber A r).card ≠ 2) =
      (offReflections A).filter (fun r => (fiber A r).card = 1) := by
    ext r
    simp only [mem_filter]
    exact and_congr_right fun hr => by rcases hsize r hr with h₁ | h₂ <;> simp [*]
  rw [hsingle] at hpartition
  have htotal := sum_fiber hc
  omega

#print axioms physical_equality
#print axioms fiber_structure
#print axioms fiber_counts

end Score27
