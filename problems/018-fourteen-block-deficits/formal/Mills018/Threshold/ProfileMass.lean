module

public import Mills018.Threshold.Quint

@[expose] public section
open Finset L14
namespace Mills018.Threshold.Near

variable (z : Near)

theorem profile_mass_bounds (hF : z.F.card = 11) :
    3600 ≤ z.H ∧ z.H ≤ 3768 ∧ z.S ≤ 168 ∧ z.D = z.H - 2744 := by
  have hD : z.D = z.H - 2744 := by norm_num [D, hF, W]; ring
  have hl := z.deficit_min
  have hE := z.high_le_excess
  have hupper := hE.trans z.excess_le
  have hslack : z.S ≤ 168 := by unfold S; rw [W_eq]; linarith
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
  have hs : z.H ≤ z.E - z.H + (qs.card : ℝ) * 1842 := by
    rw [z.excess_sub_high, H]
    have hq : (qs.card : ℝ) * 1842 =
        ∑ p ∈ z.G, if p.card = 5 then (1842 : ℝ) else 0 := by
      rw [← sum_filter]
      change (qs.card : ℝ) * 1842 = ∑ _p ∈ qs, (1842 : ℝ)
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

private theorem degree_impossible (hF : z.F.card = 11) {a b c : Edge}
    (ha : a.card = 5) (hb : b.card = 5) (hc : c.card ≤ 5)
    (hload : ∀ x : Fin 14, (4116 : ℝ) ≤ load z.F z.w x +
      (if x ∈ a then 1842 else 0) + (if x ∈ b then 1842 else 0) +
      (if x ∈ c then 504 else 0)) : False := by
  have localDegree (x : Fin 14) : 5 ≤ z.degree x +
      (if x ∈ a then 2 else 0) + (if x ∈ b then 2 else 0) + (if x ∈ c then 1 else 0) := by
    have high : load z.F z.w x ≤ 1028 * (z.degree x : ℝ) := by
      rw [load, ← sum_filter]
      calc
        _ ≤ ∑ _p ∈ z.F.filter (fun p => x ∈ p), (1028 : ℝ) :=
          sum_le_sum fun p hp => z.weightFour p (mem_filter.mp hp).1
        _ = _ := by simp [degree, mul_comm]
    have point := hload x
    have lower (r : ℕ) (hlt : (1028 : ℝ) * (r : ℝ) < load z.F z.w x) : r + 1 ≤ z.degree x := by
      by_contra! h
      have hr : (z.degree x : ℝ) ≤ r := by exact_mod_cast (show z.degree x ≤ r by omega)
      linarith
    by_cases hxa : x ∈ a <;> by_cases hxb : x ∈ b <;> by_cases hxc : x ∈ c <;>
      simp [hxa, hxb, hxc] at point ⊢
    all_goals first
      | omega
      | have h := lower 4 (by norm_num; linarith); omega
      | have h := lower 3 (by norm_num; linarith); omega
      | have h := lower 2 (by norm_num; linarith); omega
      | have h := lower 1 (by norm_num; linarith); omega
      | have h := z.fourAtVertex x; omega
  have hdegree : (∑ x : Fin 14, z.degree x) = 44 := by
    have h := sumLoadsOn z.F (fun _ => (1 : ℝ)) (univ : Edge)
    simp only [load, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, univ_inter] at h
    have e : (∑ p ∈ z.F, (p.card : ℝ)) = 44 := by
      calc
        _ = ∑ _p ∈ z.F, (4 : ℝ) := sum_congr rfl fun p hp => by rw [(z.mem_F.mp hp).2]; norm_num
        _ = _ := by norm_num [hF]
    exact_mod_cast h.trans e
  have htotal := sum_le_sum (s := (univ : Edge)) (fun x _ => localDegree x)
  simp [sum_add_distrib, hdegree, ha, hb] at htotal
  omega

private theorem leftover_impossible (hF : z.F.card = 11) {a b c : Edge}
    (ha : a ∈ z.G) (hb : b ∈ z.G) (hne : a ≠ b) (hqa : a.card = 5) (hqb : b.card = 5)
    (hc : c.card ≤ 5)
    (hleft : ∀ x : Fin 14, load ((z.G.erase a).erase b) z.w x + z.slack x ≤
      168 + (if x ∈ c then 504 else 0)) : False := by
  apply z.degree_impossible hF hqa hqb hc
  intro x
  have hba := mem_erase.mpr ⟨hne.symm, hb⟩
  have hpart := z.sum_parts (fun p => if x ∈ p then z.w p else 0)
  change load z.F z.w x + load z.G z.w x = load z.s z.w x at hpart
  have e : load ((z.G.erase a).erase b) z.w x + (if x ∈ a then z.w a else 0) +
      (if x ∈ b then z.w b else 0) = load z.G z.w x := by
    unfold load
    linarith [sum_erase_add z.G (fun p => if x ∈ p then z.w p else 0) ha,
      sum_erase_add (z.G.erase a) (fun p => if x ∈ p then z.w p else 0) hba]
  have hslack : z.slack x = 4284 - load z.s z.w x := rfl
  have hcapa := z.weightFive a ha hqa
  have hcapb := z.weightFive b hb hqb
  have hloc := hleft x
  by_cases hxa : x ∈ a <;> by_cases hxb : x ∈ b <;>
    simp only [hxa, hxb, ite_true, ite_false] at e ⊢ <;> linarith

theorem profile_high (hF : z.F.card = 11) :
    z.G.card = 3 ∧ ∀ p ∈ z.G, p.card = 5 ∧ 3*(z.H-3600) < z.w p := by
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
    apply z.leftover_impossible hF ha hb hab hqa hqb (c := ∅) (by simp)
    intro x
    have hlocal : load leftovers z.w x ≤ ∑ p ∈ leftovers, z.w p := by
      apply sum_le_sum
      intro p hp
      split_ifs
      · exact le_rfl
      · exact (z.hw p (z.highSubset (mem_of_mem_erase (mem_of_mem_erase hp)))).le
    have hslack : z.slack x ≤ z.S := by
      rw [← z.sum_slack]
      exact single_le_sum (fun i _ => z.slackNonneg i) (mem_univ x)
    obtain ⟨hH, _, _, _⟩ := z.profile_mass_bounds hF
    have htot : z.S = 3768 - z.E := by norm_num [S, W]
    simp only [notMem_empty, ite_false, add_zero]
    linarith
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
  have er : (z.G.erase q).erase r = {p} := by
    have eqq : q ≠ p := (mem_erase.mp hqe).1
    have erp : r ≠ p := (mem_erase.mp hre).1
    ext x
    by_cases hp' : x = p
    · subst x
      simp [hp, Ne.symm eqq, Ne.symm erp]
    · have erase_eq : x ∈ z.G.erase p ↔ x ∈ z.G := by simp [hp']
      have hmem : x ∈ z.G ↔ x = q ∨ x = r := by rw [← erase_eq, hpair]; simp
      simp [hmem, hp']; tauto
  apply z.leftover_impossible hF hq hr hqr (quint q hq) (quint r hr) (c := p) (by rw [quint p hp])
  intro x
  have hw : z.w p ≤ 504 := by linarith [(z.profile_mass_bounds hF).2.1]
  have hslack : z.slack x ≤ 168 := by
    refine (show z.slack x ≤ z.S from ?_).trans (z.profile_mass_bounds hF).2.2.1
    rw [← z.sum_slack]
    exact single_le_sum (fun i _ => z.slackNonneg i) (mem_univ x)
  rw [er]
  by_cases hxp : x ∈ p <;> simp [load, hxp] <;> linarith

end Mills018.Threshold.Near
