module

public import Mills018.Threshold.Quint

@[expose] public section
open Finset L14
namespace Mills018.Threshold.Near

variable (z : Near)

theorem profile_mass_bounds (hF : z.F.card = 11) :
    5364 ≤ z.H ∧ z.H ≤ 5448 ∧ z.S ≤ 84 ∧ z.D = z.H - 4144 := by
  have hD : z.D = z.H - 4144 := by norm_num [D, hF, W]; ring
  have hl := z.deficit_min
  have hE := z.high_le_excess
  have hupper := hE.trans z.excess_le
  have hslack : z.S ≤ 84 := by unfold S; rw [W_eq]; linarith
  exact ⟨by linarith, hupper, hslack, hD⟩

private theorem excess_sub_high :
    z.E - z.H = ∑ p ∈ z.G, ((p.card : ℝ) - 5) * z.w p := by
  rw [z.excessHigh, H, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  ring

private theorem rank_budget (p : Edge) (hp : p ∈ z.G) :
    0 ≤ ((p.card : ℝ) - 5) * z.w p := by
  have hc : (5 : ℝ) ≤ p.card := by
    exact_mod_cast (show 5 ≤ p.card from (z.mem_G.mp hp).2)
  exact mul_nonneg (sub_nonneg.mpr hc) (z.hw p (z.highSubset hp)).le

private theorem two_quints (hF : z.F.card = 11) :
    ∃ a b, a ∈ z.G ∧ b ∈ z.G ∧ a ≠ b ∧ a.card = 5 ∧ b.card = 5 := by
  obtain ⟨hl, _, _, _⟩ := z.profile_mass_bounds hF
  let qs := z.G.filter (fun p => p.card = 5)
  have hs : z.H ≤ z.E - z.H + (qs.card : ℝ) * 2703 := by
    rw [z.excess_sub_high, H]
    have hq : (qs.card : ℝ) * 2703 =
        ∑ p ∈ z.G, if p.card = 5 then (2703 : ℝ) else 0 := by
      rw [← sum_filter]
      change (qs.card : ℝ) * 2703 = ∑ _p ∈ qs, (2703 : ℝ)
      simp
    rw [hq, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    split_ifs with h
    · simpa [h] using z.weightFive p hp h
    · have hc : (6 : ℝ) ≤ p.card := by
        exact_mod_cast (show 6 ≤ p.card by have := (z.mem_G.mp hp).2; omega)
      simpa only [add_zero, one_mul] using
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (p.card : ℝ) - 5 by linarith)
          (z.hw p (z.highSubset hp)).le
  have hq : 1 < qs.card := by
    by_contra! h
    have hr : (qs.card : ℝ) ≤ 1 := by exact_mod_cast h
    linarith [z.excess_le]
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hq
  exact ⟨a,b,(mem_filter.mp ha).1,(mem_filter.mp hb).1,hab,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

private theorem pair_impossible (hF : z.F.card = 11) {a b : Edge}
    (ha : a ∈ z.G) (hb : b ∈ z.G) (hne : a ≠ b) (hqa : a.card = 5) (hqb : b.card = 5)
    (hc : z.H-z.w a-z.w b ≤ 5448-z.H ∨ z.H-z.w a-z.w b ≤ 3*(z.H-5364)) :
    False := by
  have pack (p q : Edge) (hp : p ∈ z.G) (hq : q ∈ z.G) (hne' : p ≠ q)
      (h5p : p.card = 5) (h5q : q.card = 5) (hord : z.w q ≤ z.w p)
      (hc' : z.H-z.w p-z.w q ≤ 5448-z.H ∨ z.H-z.w p-z.w q ≤ 3*(z.H-5364)) :
      False := by
    obtain ⟨hl,hu,_,_⟩ := z.profile_mass_bounds hF
    have hcap := z.weightFive p hp h5p
    have hB : 10812-4*z.w p < z.w q := by
      rcases hc' with h | h <;> linarith
    have hload : 3008 < 6300-z.w p-(z.H-z.w p-z.w q)-(10812-4*z.w p) := by
      rcases hc' with h | h <;> linarith
    have := z.quint_pack hne' hp hq h5p hB hload
    omega
  rcases le_total (z.w b) (z.w a) with h | h
  · exact pack a b ha hb hne hqa hqb h hc
  · have he : z.H-z.w b-z.w a = z.H-z.w a-z.w b := by ring
    exact pack b a hb ha hne.symm hqb hqa h (he.symm ▸ hc)

theorem profile_high (hF : z.F.card = 11) :
    z.G.card = 3 ∧ ∀ p ∈ z.G, p.card = 5 ∧ 3*(z.H-5364) < z.w p := by
  have hGle : z.G.card ≤ 3 := by have := z.card_parts; have := z.hs; omega
  obtain ⟨a,b,ha,hb,hab,hqa,hqb⟩ := z.two_quints hF
  have hba : b ∈ z.G.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  let leftovers := (z.G.erase a).erase b
  have hc0 : leftovers.card = z.G.card - 2 := by
    simp [leftovers, card_erase_of_mem hba, card_erase_of_mem ha]
    omega
  have hsum : (∑ p ∈ leftovers, z.w p) = z.H - z.w a - z.w b := by
    dsimp only [leftovers]
    have h₁ := sum_erase_add z.G z.w ha
    have h₂ := sum_erase_add (z.G.erase a) z.w hba
    unfold H
    linarith
  have hevery : ∃ c ∈ leftovers, c.card = 5 := by
    by_contra! hnone
    apply z.pair_impossible hF ha hb hab hqa hqb
    left
    have hsum_le : (∑ p ∈ leftovers, z.w p) ≤ z.E - z.H := by
      rw [z.excess_sub_high]
      calc
        _ ≤ ∑ p ∈ leftovers, ((p.card : ℝ)-5)*z.w p := by
          apply sum_le_sum
          intro p hp
          have hpG : p ∈ z.G := mem_of_mem_erase (mem_of_mem_erase hp)
          have hr : (6 : ℝ) ≤ p.card := by
            exact_mod_cast (show 6 ≤ p.card by
              have := (z.mem_G.mp hpG).2
              have := hnone p hp
              omega)
          simpa using
            mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (p.card : ℝ)-5 by linarith)
              (z.hw p (z.highSubset hpG)).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          ((erase_subset b (z.G.erase a)).trans (erase_subset a z.G))
          (fun p hp _ => z.rank_budget p hp)
    linarith [z.excess_le]
  obtain ⟨c,hc,hqc⟩ := hevery
  have hGc : z.G.card = 3 := by
    have := card_pos.mpr ⟨c,hc⟩
    omega
  have hcne : c ≠ b ∧ c ≠ a := ⟨(mem_erase.mp hc).1,(mem_erase.mp (mem_of_mem_erase hc)).1⟩
  have hG : z.G = {a,b,c} := by
    have hsub : ({a,b,c} : Finset Edge) ⊆ z.G := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact mem_of_mem_erase (mem_of_mem_erase hc)
    have hcard : ({a,b,c} : Finset Edge).card = 3 := by
      simp [card_insert_of_notMem,hab,Ne.symm hcne.1,Ne.symm hcne.2]
    exact (eq_of_subset_of_card_le hsub (hGc.trans hcard.symm).le).symm
  have quint (p : Edge) (hp : p ∈ z.G) : p.card = 5 := by
    rw [hG] at hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  refine ⟨hGc,fun p hp => ⟨quint p hp,?_⟩⟩
  by_contra! hl
  have hd : (z.G.erase p).card = 2 := by simp [card_erase_of_mem hp,hGc]
  obtain ⟨q,r,hqr,hpair⟩ := card_eq_two.mp hd
  have hqe : q ∈ z.G.erase p := by simp [hpair]
  have hre : r ∈ z.G.erase p := by simp [hpair]
  have hq := mem_of_mem_erase hqe
  have hr := mem_of_mem_erase hre
  have hsum' : z.H = z.w q + z.w r + z.w p := by
    unfold H
    rw [← sum_erase_add z.G z.w hp,hpair,sum_insert (by simpa using hqr),sum_singleton]
  exact z.pair_impossible hF hq hr hqr (quint q hq) (quint r hr) (Or.inr (by linarith))

end Mills018.Threshold.Near
