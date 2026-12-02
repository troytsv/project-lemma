import OddDerived

namespace Design16.IdealDerived

open Finset Design16.OddDerived
variable {α : Type} [DecidableEq α]

private def extra (F : Finset (Finset α)) (T : Finset α) :=
  count F T - 1

private def rowExtra (F : Finset (Finset α)) (A : Finset α) :=
  ∑ T ∈ A.powersetCard 3, extra F T

private def score (j : ℕ) : ℤ :=
  3 * (j.choose 3 : ℤ) + j - 2 * (j.choose 2 : ℤ)

private theorem aggregate {F : Finset (Finset α)} {U : Finset α}
    (hu : U.card = 15) (hF : F.card = 35)
    (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = 6)
    (ht : ∀ T ⊆ U, T.card = 3 → count F T = 1 ∨ count F T = 2) :
    ∑ A ∈ F, rowExtra F A = 490 := by
  have hextra : ∑ T ∈ U.powersetCard 3, extra F T = 245 := by
    have hs : ∑ T ∈ U.powersetCard 3, count F T = 700 := by
      rw [moments]
      calc
        _ = ∑ _B ∈ F, 20 := by
          apply sum_congr rfl
          intro B hB
          rw [inter_eq_right.mpr (hk B hB).1, (hk B hB).2]
          decide
        _ = _ := by simp [hF]
    have he : ∑ T ∈ U.powersetCard 3, count F T =
        ∑ T ∈ U.powersetCard 3, (1 + extra F T) := by
      apply sum_congr rfl
      intro T hT
      have h := mem_powersetCard.mp hT
      rcases ht T h.1 h.2 with h | h <;> simp [extra, h]
    rw [sum_add_distrib] at he
    have z : ∑ _T ∈ U.powersetCard 3, 1 = 455 := by
      simp [card_powersetCard, hu]
      decide
    omega
  calc
    _ = ∑ A ∈ F, ∑ T ∈ U.powersetCard 3, if T ⊆ A then extra F T else 0 := by
      apply sum_congr rfl
      intro A hA
      unfold rowExtra
      rw [← sum_filter]
      have eq : (U.powersetCard 3).filter (fun T => T ⊆ A) = A.powersetCard 3 := by
        ext T
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (hk A hA).1,h.2⟩,h.1⟩⟩
      rw [eq]
    _ = ∑ T ∈ U.powersetCard 3, ∑ A ∈ F, if T ⊆ A then extra F T else 0 := sum_comm
    _ = ∑ T ∈ U.powersetCard 3, 2 * extra F T := by
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter, sum_const, smul_eq_mul]
      change count F T * extra F T = _
      have h := mem_powersetCard.mp hT
      rcases ht T h.1 h.2 with h | h <;> simp [extra,h]
    _ = _ := by rw [← mul_sum, hextra]; decide

private theorem rowMoments {F : Finset (Finset α)} {U A : Finset α}
    (hA : A ∈ F) (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = 6)
    (hp : ∀ T ⊆ U, T.card = 2 → count F T = 5)
    (hd : ∀ x ∈ U, count F {x} = 14)
    (ht : ∀ T ⊆ U, T.card = 3 → count F T = 1 ∨ count F T = 2) :
    (∑ B ∈ F, (A ∩ B).card) = 84 ∧
    (∑ B ∈ F, (A ∩ B).card.choose 2) = 75 ∧
    (∑ B ∈ F, (A ∩ B).card.choose 3) = 20 + rowExtra F A := by
  obtain ⟨has,hac⟩ := hk A hA
  refine ⟨?_, ?_, ?_⟩
  · have eq : (∑ B ∈ F, (A ∩ B).card) = ∑ B ∈ F, (A ∩ B).card.choose 1 :=
      sum_congr rfl (fun _ _ => (Nat.choose_one_right _).symm)
    rw [eq, ← moments]
    calc
      _ = ∑ _S ∈ A.powersetCard 1, 14 := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨hSA,hS1⟩ := mem_powersetCard.mp hS
        obtain ⟨x,rfl⟩ := card_eq_one.mp hS1
        exact hd x (has (singleton_subset_iff.mp hSA))
      _ = _ := by simp [card_powersetCard,hac]
  · rw [← moments]
    calc
      _ = ∑ _S ∈ A.powersetCard 2, 5 := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨hSA,hS2⟩ := mem_powersetCard.mp hS
        exact hp S (hSA.trans has) hS2
      _ = _ := by simp [card_powersetCard,hac]; decide
  · rw [← moments]
    calc
      _ = ∑ T ∈ A.powersetCard 3, (1 + extra F T) := by
        apply sum_congr rfl
        intro T hT
        obtain ⟨hTA,hT3⟩ := mem_powersetCard.mp hT
        rcases ht T (hTA.trans has) hT3 with h | h <;> simp [extra,h]
      _ = _ := by rw [sum_add_distrib]; simp [rowExtra,card_powersetCard,hac]; decide

private theorem rowScore {F : Finset (Finset α)} {U A : Finset α}
    (hA : A ∈ F) (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = 6)
    (hp : ∀ T ⊆ U, T.card = 2 → count F T = 5)
    (hd : ∀ x ∈ U, count F {x} = 14)
    (ht : ∀ T ⊆ U, T.card = 3 → count F T = 1 ∨ count F T = 2) :
    ∑ B ∈ F.erase A, score (A ∩ B).card = 3 * (rowExtra F A : ℤ) - 42 := by
  obtain ⟨m1,m2,m3⟩ := rowMoments hA hk hp hd ht
  have h1 : (∑ B ∈ F, ((A ∩ B).card : ℤ)) = 84 := by exact_mod_cast m1
  have h2 : (∑ B ∈ F, ((A ∩ B).card.choose 2 : ℤ)) = 75 := by exact_mod_cast m2
  have h3 : (∑ B ∈ F, ((A ∩ B).card.choose 3 : ℤ)) = 20 + (rowExtra F A : ℤ) := by
    exact_mod_cast m3
  have hs : ∑ B ∈ F, score (A ∩ B).card = 3 * (rowExtra F A : ℤ) - 6 := by
    unfold score
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h1,h2,h3]
    ring
  have split := sum_erase_add F (fun B => score (A ∩ B).card) hA
  have value : score (A ∩ A).card = 36 := by rw [inter_self,(hk A hA).2]; decide
  rw [value,hs] at split
  omega

private theorem local_zero {A B : Finset α} (hA : A.card = 6) (hB : B.card = 6) (hne : B ≠ A) :
    0 ≤ score (A ∩ B).card ∧
      (score (A ∩ B).card = 0 ↔ (A ∩ B).card = 0 ∨ (A ∩ B).card = 2 ∨ (A ∩ B).card = 3) := by
  have hbound : (A ∩ B).card ≤ 6 := (card_le_card inter_subset_left).trans_eq hA
  have hlt : (A ∩ B).card < 6 := by
    by_contra! hn
    have ha : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (hA ▸ hn)
    have hb : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hB ▸ hn)
    exact hne (hb.symm.trans ha)
  interval_cases (A ∩ B).card <;> decide

theorem ideal_intersections {F : Finset (Finset α)} {U : Finset α}
    (hu : U.card = 15) (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = 6)
    (hp : ∀ T ⊆ U, T.card = 2 → count F T = 5)
    (ht : ∀ T ⊆ U, T.card = 3 → count F T = 1 ∨ count F T = 2) :
    ∀ A ∈ F, (∀ B ∈ F, B ≠ A →
      (A ∩ B).card = 0 ∨ (A ∩ B).card = 2 ∨ (A ∩ B).card = 3) ∧
      (F.filter fun B => Disjoint A B).card = 2 := by
  obtain ⟨hF,hd⟩ := two_parameters hu hk hp
  have htotal := aggregate hu hF hk ht
  have nz (A B : Finset α) (hA : A ∈ F) (hB : B ∈ F.erase A) :
      0 ≤ score (A ∩ B).card := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hB
    exact (local_zero (hk A hA).2 (hk B hmem).2 hne).1
  have total_zero : ∑ A ∈ F, ∑ B ∈ F.erase A, score (A ∩ B).card = 0 := by
    calc
      _ = ∑ A ∈ F, (3 * (rowExtra F A : ℤ) - 42) := by
        apply sum_congr rfl
        intro A hA
        exact rowScore hA hk hp hd ht
      _ = _ := by
        have v : (∑ A ∈ F, (rowExtra F A : ℤ)) = 490 := by exact_mod_cast htotal
        rw [sum_sub_distrib, ← mul_sum, v]
        simp [hF]
  intro A hA
  have row_zero := (sum_eq_zero_iff_of_nonneg (fun A hA => sum_nonneg (fun B hB => nz A B hA hB))).mp total_zero A hA
  have allowed (B : Finset α) (hB : B ∈ F) (hne : B ≠ A) :=
    (local_zero (hk A hA).2 (hk B hB).2 hne).2.mp
      ((sum_eq_zero_iff_of_nonneg (fun B hB => nz A B hA hB)).mp row_zero B (mem_erase.mpr ⟨hne,hB⟩))
  refine ⟨allowed, ?_⟩
  obtain ⟨m1,m2,_⟩ := rowMoments hA hk hp hd ht
  have h1 : (∑ B ∈ F, ((A ∩ B).card : ℤ)) = 84 := by exact_mod_cast m1
  have h2 : (∑ B ∈ F, ((A ∩ B).card.choose 2 : ℤ)) = 75 := by exact_mod_cast m2
  have line (B : Finset α) (hB : B ∈ F) :
      (if Disjoint A B then (3 : ℤ) else 0) + (if B = A then 6 else 0) =
       3 - 2 * (A ∩ B).card + ((A ∩ B).card.choose 2 : ℤ) := by
    have iff0 : Disjoint A B ↔ (A ∩ B).card = 0 := by
      rw [card_eq_zero, disjoint_iff_inter_eq_empty]
    simp only [iff0]
    by_cases h : B = A
    · subst B
      rw [inter_self, (hk A hA).2]
      simp; decide
    · rw [ite_eq_right h]
      rcases allowed B hB h with h0 | h2 | h3
      · rw [h0]; decide
      · rw [h2]; decide
      · rw [h3]; decide
  have total := sum_congr rfl line
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1,h2] at total
  rw [← sum_filter] at total
  simp [hF,hA] at total
  omega

theorem physical_ideal_intersections (F : Finset (Finset (Fin 15)))
    (hk : ∀ B ∈ F, B.card = 6)
    (hp : ∀ T : Finset (Fin 15), T.card = 2 → (F.filter (fun B => T ⊆ B)).card = 5)
    (ht : ∀ T : Finset (Fin 15), T.card = 3 →
      (F.filter (fun B => T ⊆ B)).card = 1 ∨ (F.filter (fun B => T ⊆ B)).card = 2) :
    ∀ A ∈ F, (∀ B ∈ F, B ≠ A →
      (A ∩ B).card = 0 ∨ (A ∩ B).card = 2 ∨ (A ∩ B).card = 3) ∧
      (F.filter fun B => Disjoint A B).card = 2 := by
  exact ideal_intersections (U := univ) (by decide)
    (fun B hB => ⟨subset_univ _, hk B hB⟩) (fun T _ => hp T) (fun T _ => ht T)

end Design16.IdealDerived



