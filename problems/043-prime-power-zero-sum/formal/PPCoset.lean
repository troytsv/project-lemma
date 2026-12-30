import PPAnchor

/-!
A direct proof of Li, Ling, Sun and Zhu (arXiv:2610.19965v1), Lemma 3.2(i).
Only the group laws and an annihilator of the projected terms enter here.
-/

namespace PrimePowerSum

open Finset

variable {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq ι]

/-- The sum on an actual set of indices is forced by any disjoint cancelling set. -/
private theorem lift_cancel (b : ι → G) (g : ι → H)
    (hbad : ∀ s : Finset ι, ∑ j ∈ s, b j = 0 → ∑ j ∈ s, g j = 0)
    (u v : Finset ι) (hdis : Disjoint u v)
    (hc : ∑ j ∈ v, b j = -(∑ j ∈ u, b j)) :
    (∑ j ∈ u, g j) + ∑ j ∈ v, g j = 0 := by
  rw [← sum_union hdis]
  apply hbad
  rw [sum_union hdis, hc, add_neg_cancel]

variable [Fintype ι]

theorem of_opposite {n : ℕ} (b : ι → G) (g : ι → H)
    (ho : Opposite b) (hperiod : ∀ i, n • b i = 0) (hadm : ∀ i, n • g i ≠ 0) :
    ∃ s : Finset ι, s.Nonempty ∧ ∑ j ∈ s, b j = 0 ∧ ∑ j ∈ s, g j ≠ 0 := by
  classical
  by_contra h
  have hbad : ∀ s : Finset ι, ∑ j ∈ s, b j = 0 → ∑ j ∈ s, g j = 0 := by
    intro s hs
    by_cases he : s.Nonempty
    · by_contra hn
      exact h ⟨s, he, hs, hn⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty]
  obtain ⟨i, t, x, hit, hcoset⟩ := ho
  let R := univ \ t
  have hi : i ∈ R := mem_sdiff.mpr ⟨mem_univ _, hit⟩
  have hsub : ∀ u ⊆ R.erase i, u ⊆ R := fun _ hu => hu.trans (erase_subset i R)
  have hdet : ∀ (k : ℕ) (u v : Finset ι), u ⊆ R → v ⊆ R →
      ∑ j ∈ u, b j = x + k • b i → ∑ j ∈ v, b j = x + k • b i →
      ∑ j ∈ u, g j = ∑ j ∈ v, g j := by
    intro k u v hu hv hbu hbv
    obtain ⟨c, hc, hbc⟩ := (hcoset k).2
    have hd : ∀ z ⊆ R, Disjoint z c := by
      intro z hz
      exact disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp (hz hj)).2 (hc hk)
    have huc := lift_cancel b g hbad u c (hd u hu) (by rw [hbu, hbc])
    have hvc := lift_cancel b g hbad v c (hd v hv) (by rw [hbv, hbc])
    exact add_right_cancel (huc.trans hvc.symm)
  obtain ⟨start, hstart, hs⟩ := (hcoset 0).1
  rw [zero_smul, add_zero] at hs
  -- For each new step use a fresh representative omitting i.
  have move : ∀ (k : ℕ) (u : Finset ι), u ⊆ R.erase i →
      ∑ j ∈ u, b j = x + k • b i →
      ∑ j ∈ u, g j = (∑ j ∈ start, g j) + k • g i := by
    intro k
    induction k with
    | zero =>
      intro u hu hbu
      rw [zero_smul, add_zero]
      exact hdet 0 u start (hsub _ hu) (hsub _ hstart) hbu
        (by rw [zero_smul, add_zero, hs])
    | succ k ih =>
      intro u hu hbu
      obtain ⟨v, hv, hbv⟩ := (hcoset k).1
      have hiv : i ∉ v := fun hm => (mem_erase.mp (hv hm)).1 rfl
      have hnext : ∑ j ∈ insert i v, b j = x + (k + 1) • b i := by
        rw [sum_insert hiv, hbv, succ_nsmul, add_comm (b i), add_assoc]
      rw [hdet (k + 1) u (insert i v) (hsub _ hu) (insert_subset hi (hsub _ hv)) hbu hnext,
          sum_insert hiv, ih v hv hbv, succ_nsmul, add_comm (g i), add_assoc]
  have hret := move n start hstart (by rw [hperiod, add_zero, hs])
  exact hadm i (add_left_cancel (hret.symm.trans (add_zero _).symm))

end PrimePowerSum
