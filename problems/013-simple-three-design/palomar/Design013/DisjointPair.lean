module

public import Design013.FourthOrder

@[expose] public section

namespace Design16.DisjointPair
open Finset
open Design16.FourthOrder (Points lower)

private theorem choose_trace (C A : Points) (p : ℕ) :
    (C ∩ A).card.choose p = ∑ S ∈ A.powersetCard p, if S ⊆ C then 1 else 0 := by
  have within : (C ∩ A).powersetCard p = (A.powersetCard p).filter (· ⊆ C) := by
    ext S
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  rw [← card_powersetCard, within]
  simp

/-- Mixed subset-incidence moments of two disjoint point sets. -/
theorem mixed_moment (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hAB : Disjoint A B) (p q : ℕ) (hdegree : p + q ≤ 3) :
    (∑ C ∈ D, (C ∩ A).card.choose p * (C ∩ B).card.choose q) =
      A.card.choose p * B.card.choose q * FourthOrder.multiplicity (p + q) := by
  classical
  calc
    _ = ∑ C ∈ D, ∑ S ∈ A.powersetCard p, ∑ T ∈ B.powersetCard q,
          (if S ∪ T ⊆ C then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro C _
      rw [choose_trace C A, choose_trace C B, sum_mul]
      apply sum_congr rfl
      intro S _
      rw [mul_sum]
      apply sum_congr rfl
      intro T _
      by_cases hS : S ⊆ C <;> by_cases hT : T ⊆ C <;> simp [union_subset_iff, hS, hT]
    _ = ∑ S ∈ A.powersetCard p, ∑ T ∈ B.powersetCard q, ∑ C ∈ D,
          (if S ∪ T ⊆ C then 1 else 0 : ℕ) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ _S ∈ A.powersetCard p, ∑ _T ∈ B.powersetCard q, FourthOrder.multiplicity (p + q) := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro T hT
      have hSA := (mem_powersetCard.mp hS).1
      have hTB := (mem_powersetCard.mp hT).1
      have card_union : (S ∪ T).card = p + q := by
        rw [card_union_of_disjoint (hAB.mono hSA hTB), (mem_powersetCard.mp hS).2,
          (mem_powersetCard.mp hT).2]
      have low := lower D id sz bal (S ∪ T) (by rwa [card_union])
      simpa [card_union] using low
    _ = _ := by simp [mul_assoc]

private def basis (a b p q : ℕ) : ℤ := (a.choose p * b.choose q : ℕ)

private def price (a b : ℕ) : ℤ :=
  -60 * basis a b 0 1 + 150 * basis a b 1 0 +
  20 * basis a b 0 2 - 15 * basis a b 1 1 - 120 * basis a b 2 0 +
  24 * basis a b 0 3 - 11 * basis a b 1 2 + 24 * basis a b 2 1 + 24 * basis a b 3 0

private theorem all_price (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hAB : Disjoint A B) (sA : A.card = 7) (sB : B.card = 7) :
    (∑ C ∈ D, price (C ∩ A).card (C ∩ B).card) = 315 := by
  have m (p q : ℕ) (h : p + q ≤ 3) :
      (∑ C ∈ D, basis (C ∩ A).card (C ∩ B).card p q) =
        ((Nat.choose 7 p * Nat.choose 7 q * FourthOrder.multiplicity (p + q) : ℕ) : ℤ) := by
    have e := mixed_moment D sz bal A B hAB p q h
    rw [sA, sB] at e
    unfold basis
    exact_mod_cast e
  simp only [price, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [m 0 1 (by decide), m 1 0 (by decide), m 0 2 (by decide), m 1 1 (by decide),
    m 2 0 (by decide), m 0 3 (by decide), m 1 2 (by decide), m 2 1 (by decide), m 3 0 (by decide)]
  decide

private def spot (a b p q : ℕ) : ℤ := if a = p ∧ b = q then 1 else 0

private def weight (a b : ℕ) : ℤ :=
  4 * spot a b 0 5 + 3 * spot a b 1 5 + 2 * spot a b 2 5 + spot a b 3 2

private def signedWeight (a b : ℕ) : ℤ :=
  weight a b + 12 * spot a b 0 6 + 9 * spot a b 1 6 -
    (6 * spot a b 5 0 + 3 * spot a b 5 1 + spot a b 5 2 +
      12 * spot a b 6 0 + 6 * spot a b 6 1)

private theorem price_on_cells (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 6)
    (hlo : 5 ≤ a + b) (hhi : a + b ≤ 7) : price a b = 35 * signedWeight a b := by
  interval_cases a <;> interval_cases b <;>
    norm_num [price, basis, weight, signedWeight, spot, Nat.choose] at *

private theorem intersections_bounds (A B C : Points) (hAB : Disjoint A B)
    (sA : A.card = 7) (sB : B.card = 7) (sC : C.card = 7) :
    5 ≤ (C ∩ A).card + (C ∩ B).card ∧ (C ∩ A).card + (C ∩ B).card ≤ 7 := by
  have e : (C ∩ (A ∪ B)).card = (C ∩ A).card + (C ∩ B).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint]
    exact hAB.mono inter_subset_right inter_subset_right
  have hcard : (A ∪ B).card = 14 := by rw [card_union_of_disjoint hAB, sA, sB]
  have two : ((univ : Points) \ (A ∪ B)).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard]
  have hle := card_le_card (sdiff_subset_sdiff_left (u := A ∪ B) (subset_univ C))
  have hsum := card_sdiff_add_card_inter C (A ∪ B)
  omega

private theorem anchors_ne (A B : Points) (hAB : Disjoint A B) (sA : A.card = 7) : A ≠ B := by
  intro h
  have ea : A = ∅ := by simpa [← h] using hAB
  simp [ea] at sA

private theorem intersection_le_six (C A : Points) (hne : C ≠ A)
    (sC : C.card = 7) (sA : A.card = 7) : (C ∩ A).card ≤ 6 := by
  by_contra h
  have upper := card_le_card (inter_subset_left (s₁ := C) (s₂ := A))
  have seven : (C ∩ A).card = 7 := by omega
  have eqC : C ∩ A = C := eq_of_subset_of_card_le inter_subset_left (by omega)
  have eqA : C ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (eqC.symm.trans eqA)

private theorem rest_price (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hA : A ∈ D) (hB : B ∈ D) (hAB : Disjoint A B) :
    (∑ C ∈ (D.erase A).erase B, price (C ∩ A).card (C ∩ B).card) = 105 := by
  let f (C : Points) := price (C ∩ A).card (C ∩ B).card
  have sA := sz A hA
  have sB := sz B hB
  have hne := anchors_ne A B hAB sA
  have hB' : B ∈ D.erase A := mem_erase.mpr ⟨hne.symm, hB⟩
  have disj := disjoint_iff_inter_eq_empty.mp hAB
  have evalA : f A = -630 := by simp [f, disj, sA, price, basis, Nat.choose]
  have evalB : f B = 840 := by simp [f, inter_comm B A, disj, sB, price, basis, Nat.choose]
  have sums := all_price D sz bal A B hAB sA sB
  change (∑ C ∈ (D.erase A).erase B, f C) = 105
  change (∑ C ∈ D, f C) = 315 at sums
  have h₁ := sum_erase_add (s := D) f hA
  have h₂ := sum_erase_add (s := D.erase A) f hB'
  omega

private theorem rest_signed_weight (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hA : A ∈ D) (hB : B ∈ D) (hAB : Disjoint A B) :
    (∑ C ∈ (D.erase A).erase B, signedWeight (C ∩ A).card (C ∩ B).card) = 3 := by
  have h := rest_price D sz bal A B hA hB hAB
  have eval (C : Points) (hC : C ∈ (D.erase A).erase B) :
      price (C ∩ A).card (C ∩ B).card = 35 * signedWeight (C ∩ A).card (C ∩ B).card := by
    obtain ⟨hneB, hneA, hC⟩ := mem_erase.mp hC |>.imp_right mem_erase.mp
    have sC := sz C hC
    have bounds := intersections_bounds A B C hAB (sz A hA) (sz B hB) sC
    exact price_on_cells _ _ (intersection_le_six C A hneA sC (sz A hA))
      (intersection_le_six C B hneB sC (sz B hB)) bounds.1 bounds.2
  rw [sum_congr rfl eval, ← mul_sum] at h
  omega

private theorem rest_weight (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hA : A ∈ D) (hB : B ∈ D) (hAB : Disjoint A B)
    (cap : ∀ C ∈ (D.erase A).erase B, (C ∩ A).card ≤ 4 ∧ (C ∩ B).card ≤ 5) :
    (∑ C ∈ (D.erase A).erase B, weight (C ∩ A).card (C ∩ B).card) = 3 := by
  rw [← rest_signed_weight D sz bal A B hA hB hAB]
  apply sum_congr rfl
  intro C hC
  obtain ⟨a, b⟩ := cap C hC
  have ha5 : (C ∩ A).card ≠ 5 := by omega
  have ha6 : (C ∩ A).card ≠ 6 := by omega
  have hb6 : (C ∩ B).card ≠ 6 := by omega
  simp [signedWeight, spot, ha5, ha6, hb6]

def jointCount (R : Finset Points) (A B : Points) (a b : ℕ) : ℕ :=
  (R.filter (fun C => (C ∩ A).card = a ∧ (C ∩ B).card = b)).card

/-- The signed mixed-intersection identity for any two disjoint blocks. -/
theorem signed_cells (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hA : A ∈ D) (hB : B ∈ D) (hAB : Disjoint A B) :
    let R := (D.erase A).erase B
    let n := jointCount R A B
    4 * n 0 5 + 3 * n 1 5 + 2 * n 2 5 + n 3 2 + 12 * n 0 6 + 9 * n 1 6 =
      3 + 6 * n 5 0 + 3 * n 5 1 + n 5 2 + 12 * n 6 0 + 6 * n 6 1 := by
  let R := (D.erase A).erase B
  let n := jointCount R A B
  have h := rest_signed_weight D sz bal A B hA hB hAB
  simp only [signedWeight, weight, spot, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  have signed :
      4 * (n 0 5 : ℤ) + 3 * n 1 5 + 2 * n 2 5 + n 3 2 + 12 * n 0 6 + 9 * n 1 6 =
        3 + 6 * n 5 0 + 3 * n 5 1 + n 5 2 + 12 * n 6 0 + 6 * n 6 1 := by
    change 4 * (n 0 5 : ℤ) + 3 * n 1 5 + 2 * n 2 5 + n 3 2 + 12 * n 0 6 + 9 * n 1 6 -
      (6 * n 5 0 + 3 * n 5 1 + n 5 2 + 12 * n 6 0 + 6 * n 6 1) = 3 at h
    omega
  exact_mod_cast signed

/-- The four exceptional mixed-intersection counts for a disjoint pair. -/
theorem four_cells (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hA : A ∈ D) (hB : B ∈ D) (hAB : Disjoint A B)
    (cap : ∀ C ∈ (D.erase A).erase B, (C ∩ A).card ≤ 4 ∧ (C ∩ B).card ≤ 5) :
    let R := (D.erase A).erase B
    4 * jointCount R A B 0 5 + 3 * jointCount R A B 1 5 +
      2 * jointCount R A B 2 5 + jointCount R A B 3 2 = 3 := by
  have h := rest_weight D sz bal A B hA hB hAB cap
  simp only [weight, spot, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The first block has only the given disjoint partner, and the second has
at most one five-point overlap. -/
private theorem partner_with_caps (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hA : A ∈ D) (hB : B ∈ D) (hAB : Disjoint A B)
    (cap : ∀ C ∈ (D.erase A).erase B, (C ∩ A).card ≤ 4 ∧ (C ∩ B).card ≤ 5) :
    D.filter (Disjoint A ·) = {B} ∧ (D.filter (fun C => (C ∩ B).card = 5)).card ≤ 1 := by
  let R := (D.erase A).erase B
  have sA := sz A hA
  have sB := sz B hB
  constructor
  · ext C
    simp only [mem_filter, mem_singleton]
    refine ⟨?_, fun e => e ▸ ⟨hB, hAB⟩⟩
    rintro ⟨hC, hAC⟩
    by_contra hCB
    have hCA : C ≠ A := (anchors_ne A C hAC sA).symm
    have hR : C ∈ R := mem_erase.mpr ⟨hCB, mem_erase.mpr ⟨hCA, hC⟩⟩
    have zero : (C ∩ A).card = 0 := by simp [disjoint_iff_inter_eq_empty.mp hAC.symm]
    have bounds := intersections_bounds A B C hAB sA sB (sz C hC)
    have capB := (cap C hR).2
    have five : (C ∩ B).card = 5 := by omega
    have witness : 0 < jointCount R A B 0 5 :=
      card_pos.mpr ⟨C, mem_filter.mpr ⟨hR, zero, five⟩⟩
    have h := four_cells D sz bal A B hA hB hAB cap
    change 4 * jointCount R A B 0 5 + 3 * jointCount R A B 1 5 +
      2 * jointCount R A B 2 5 + jointCount R A B 3 2 = 3 at h
    omega
  · have same : D.filter (fun C => (C ∩ B).card = 5) =
        R.filter (fun C => (C ∩ B).card = 5) := by
      ext C
      simp only [R, mem_filter, mem_erase]
      refine ⟨?_, fun h => ⟨h.1.2.2, h.2⟩⟩
      rintro ⟨hC, h5⟩
      have neA : C ≠ A := by
        rintro rfl
        simp [disjoint_iff_inter_eq_empty.mp hAB] at h5
      have neB : C ≠ B := by rintro rfl; simp [sB] at h5
      exact ⟨⟨neB, neA, hC⟩, h5⟩
    have each (C : Points) (hC : C ∈ R) :
        2 * (if (C ∩ B).card = 5 then 1 else 0 : ℤ) ≤ weight (C ∩ A).card (C ∩ B).card := by
      by_cases he : (C ∩ B).card = 5
      · have upper := (intersections_bounds A B C hAB sA sB
          (sz C (mem_of_mem_erase (mem_of_mem_erase hC)))).2
        have hsmall : (C ∩ A).card ≤ 2 := by omega
        interval_cases (C ∩ A).card <;> simp [weight, spot, he]
      · by_cases hx : (C ∩ A).card = 3 ∧ (C ∩ B).card = 2 <;> simp [weight, spot, he, hx]
    have bound := sum_le_sum (s := R) each
    have total : (∑ C ∈ R, weight (C ∩ A).card (C ∩ B).card) = 3 :=
      rest_weight D sz bal A B hA hB hAB cap
    rw [total] at bound
    simp only [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at bound
    rw [same]
    exact_mod_cast (show ((R.filter (fun C => (C ∩ B).card = 5)).card : ℤ) ≤ 1 by omega)

/-- If the first block has no intersection larger than four with another block,
it has only the given disjoint partner. That partner has no six-point overlap
and at most one five-point overlap. -/
theorem partner_and_overlap (D : Finset Points)
    (sz : ∀ C ∈ D, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A B : Points) (hA : A ∈ D) (hB : B ∈ D) (hAB : Disjoint A B)
    (cap : ∀ C ∈ (D.erase A).erase B, (C ∩ A).card ≤ 4) :
    D.filter (Disjoint A ·) = {B} ∧
      (D.filter (fun C => (C ∩ B).card = 5)).card ≤ 1 ∧
      ∀ C ∈ D.erase B, (C ∩ B).card ≤ 5 := by
  let R := (D.erase A).erase B
  let n := jointCount R A B
  have absent (a b : ℕ) (ha : 4 < a) : n a b = 0 := by
    by_contra hn
    obtain ⟨C, hC⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hR, hEq, _⟩ := mem_filter.mp hC
    have hbound := cap C hR
    omega
  have eq := signed_cells D sz bal A B hA hB hAB
  change 4 * n 0 5 + 3 * n 1 5 + 2 * n 2 5 + n 3 2 + 12 * n 0 6 + 9 * n 1 6 =
    3 + 6 * n 5 0 + 3 * n 5 1 + n 5 2 + 12 * n 6 0 + 6 * n 6 1 at eq
  rw [absent 5 0 (by decide), absent 5 1 (by decide), absent 5 2 (by decide),
    absent 6 0 (by decide), absent 6 1 (by decide)] at eq
  have hn0 : n 0 6 = 0 := by omega
  have hn1 : n 1 6 = 0 := by omega
  have sB := sz B hB
  have right_cap (C : Points) (hC : C ∈ R) : (C ∩ B).card ≤ 5 := by
    obtain ⟨hneB, hC'⟩ := mem_erase.mp hC
    have sC := sz C (mem_of_mem_erase hC')
    have upper := intersection_le_six C B hneB sC sB
    by_contra hn
    have six : (C ∩ B).card = 6 := by omega
    have bounds := intersections_bounds A B C hAB (sz A hA) sB sC
    have cases : (C ∩ A).card = 0 ∨ (C ∩ A).card = 1 := by omega
    rcases cases with h | h
    · have hpos : 0 < n 0 6 := card_pos.mpr ⟨C, mem_filter.mpr ⟨hC, h, six⟩⟩
      omega
    · have hpos : 0 < n 1 6 := card_pos.mpr ⟨C, mem_filter.mpr ⟨hC, h, six⟩⟩
      omega
  obtain ⟨unique, five⟩ := partner_with_caps D sz bal A B hA hB hAB
    (fun C hC => ⟨cap C hC, right_cap C hC⟩)
  refine ⟨unique, five, ?_⟩
  intro C hC
  by_cases e : C = A
  · subst C
    simp [disjoint_iff_inter_eq_empty.mp hAB]
  · exact right_cap C (mem_erase.mpr ⟨(mem_erase.mp hC).1, mem_erase.mpr ⟨e,
      (mem_erase.mp hC).2⟩⟩)

end Design16.DisjointPair
