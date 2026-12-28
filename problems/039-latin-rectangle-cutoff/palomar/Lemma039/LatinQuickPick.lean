module

public import Lemma039.LatinQuickBase

@[expose] public section

open Finset
namespace LatinQuick
variable {N s : ℕ} {Q : ℚ}

/-- Change a sample in one direction only, paying at most the indicated
    per-label cost on each changed label. -/
theorem pick (w : Fin N → ℚ) (T : Finset (Fin N)) (hQ : 0 < Q) (hs : 2*s ≤ N)
    (h0 : ∀ z, 0 ≤ w z) (hall : ∑ z, w z ≤ Q)
    (hc : (N:ℚ)*(∑ z ∈ T, w z) < 4*s*Q) :
    ∃ D F : Finset (Fin N), D.card = s ∧ (∀ z ∈ F, (N:ℚ)*w z ≤ 4*Q) ∧
      ((Disjoint T F ∧ D = T ∪ F) ∨ (Disjoint D F ∧ T = D ∪ F)) := by
  let cheap (A : Finset (Fin N)) := A.filter fun z => (N:ℚ)*w z ≤ 4*Q
  have sub (A : Finset (Fin N)) : cheap A ⊆ A := filter_subset _ _
  have bound (A : Finset (Fin N)) :
      4*((A \ cheap A).card:ℚ)*Q ≤ (N:ℚ)*(∑ z ∈ A, w z) := by
    calc
      _ = ∑ _z ∈ A \ cheap A, (4:ℚ)*Q := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ z ∈ A \ cheap A, (N:ℚ)*w z := by
        apply sum_le_sum
        intro z hz
        obtain ⟨ha,hn⟩ := mem_sdiff.mp hz
        exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨ha,h⟩)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun z _ _ => h0 z))
          (Nat.cast_nonneg N)
  by_cases h : T.card ≤ s
  · have ht : ∑ z ∈ Tᶜ, w z ≤ Q :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ Tᶜ) (fun z _ _ => h0 z)).trans hall
    have hb : 4 * (Tᶜ \ cheap Tᶜ).card ≤ N := by
      have hb' := le_of_mul_le_mul_right
        ((bound Tᶜ).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))) hQ
      exact_mod_cast hb'
    rw [card_sdiff_of_subset (sub Tᶜ), card_compl, Fintype.card_fin] at hb
    have enough : s - T.card ≤ (cheap Tᶜ).card := by omega
    obtain ⟨F,hF,hcF⟩ := exists_subset_card_eq enough
    have hd : Disjoint T F := disjoint_left.mpr fun z hz h' =>
      (mem_compl.mp (sub Tᶜ (hF h'))) hz
    refine ⟨T ∪ F,F,?_,fun z hz => (mem_filter.mp (hF hz)).2,Or.inl ⟨hd,rfl⟩⟩
    rw [card_union_of_disjoint hd]
    omega
  · have hb : 4 * (T \ cheap T).card < 4*s := by
      have hb' := lt_of_mul_lt_mul_right ((bound T).trans_lt hc) hQ.le
      exact_mod_cast hb'
    rw [card_sdiff_of_subset (sub T)] at hb
    have enough : T.card - s ≤ (cheap T).card := by omega
    obtain ⟨F,hF,hcF⟩ := exists_subset_card_eq enough
    have hf : F ⊆ T := fun _ hz => sub T (hF hz)
    refine ⟨T \ F,F,?_,fun z hz => (mem_filter.mp (hF hz)).2,Or.inr ⟨?_,?_⟩⟩
    · rw [card_sdiff_of_subset hf]
      omega
    · exact disjoint_left.mpr fun _ hz hz' => (mem_sdiff.mp hz).2 hz'
    · ext z
      rw [mem_union, mem_sdiff]
      by_cases hz : z ∈ F
      · exact iff_of_true (hf hz) (Or.inr hz)
      · simp [hz]

end LatinQuick
