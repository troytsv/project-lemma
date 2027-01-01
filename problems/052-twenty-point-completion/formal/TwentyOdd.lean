import Twenty

namespace Twenty

private theorem sumParity {α : Type} [DecidableEq α] (s : Finset α) (f g : α → ℕ)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
  | insert a s ha ih =>
    intro h
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.add_mod_eq_add_mod_right (∑ i ∈ s, f i)
      (h a (Finset.mem_insert_self a s))).trans (Nat.add_mod_eq_add_mod_left (g a) hs)

private theorem countIncidences (F : Family) (U : Row) :
    (∑ B ∈ F, (B ∩ U).card) = ∑ i ∈ U, (F.filter (fun B => i ∈ B)).card := by
  calc
    _ = ∑ B ∈ F, ∑ i ∈ U, if i ∈ B then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro B _
      have hinter : B ∩ U = U.filter (fun i => i ∈ B) := by
        apply Finset.ext
        intro i
        rw [Finset.mem_inter, Finset.mem_filter]
        exact and_comm
      rw [hinter, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ i ∈ U, ∑ B ∈ F, if i ∈ B then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem separate {C D : Family} (h : AllSum C) (k : HasOddTest D) : ¬ Relabel C D := by
  obtain ⟨F, hFC, hF⟩ := h
  obtain ⟨T, hT, heven⟩ := k
  rintro ⟨e, he⟩
  let U := T.image e.symm
  have himage : U.image e = T := by
    change (T.image e.symm).image e = T
    rw [Finset.image_image, e.self_comp_symm, Finset.image_id]
  have hU : U.card % 2 = 1 := by
    rw [← Finset.card_image_of_injective U e.injective, himage]
    exact hT
  have hrow : ∀ B ∈ F, (B ∩ U).card % 2 = 0 := by
    intro B hB
    rw [← Finset.card_image_of_injective (B ∩ U) e.injective,
      Finset.image_inter B U e.injective, himage]
    exact heven (B.image e) ((he B).mp (hFC hB))
  apply Nat.zero_ne_one
  calc
    (0 : ℕ) = (∑ _ ∈ F, (0 : ℕ)) % 2 := by simp
    _ = (∑ B ∈ F, (B ∩ U).card) % 2 :=
      (sumParity F (fun B => (B ∩ U).card) (fun _ => 0) hrow).symm
    _ = (∑ i ∈ U, (F.filter (fun B => i ∈ B)).card) % 2 := by
      rw [countIncidences]
    _ = (∑ _ ∈ U, (1 : ℕ)) % 2 :=
      sumParity U (fun i => (F.filter (fun B => i ∈ B)).card)
        (fun _ => 1) (fun i _ => hF i)
    _ = 1 := by rw [← Finset.card_eq_sum_ones, hU]

end Twenty
