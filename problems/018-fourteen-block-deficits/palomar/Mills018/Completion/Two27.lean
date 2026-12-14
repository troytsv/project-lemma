module

public import Mills018.Completion.Base27

@[expose] public section

open Finset L14
namespace Mills018.Threshold.End27.Near

variable (z : Near)

private theorem two27_count (hf : z.F.card = 11) : (∑ i, z.degree i) = 44 := by
  have h := sumLoadsOn z.F (fun _ => (1 : ℝ)) (univ : Edge)
  simp only [load, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, univ_inter] at h
  have e : (∑ p ∈ z.F, (p.card : ℝ)) = 44 := by
    calc
      _ = ∑ _p ∈ z.F, (4 : ℝ) := sum_congr rfl fun p hp => by rw [(z.mem_F.mp hp).2]; norm_num
      _ = _ := by norm_num [hf]
  exact_mod_cast h.trans e

private theorem two27_exist (hH : 315 ≤ z.H) :
    ∃ a b, a ∈ z.G ∧ b ∈ z.G ∧ a ≠ b ∧ a.card = 5 ∧ b.card = 5 ∧ z.w b ≤ z.w a := by
  let qs := z.G.filter (fun p => p.card = 5)
  have hs : z.H ≤ z.E - z.H + (qs.card : ℝ) * 177 := by
    have hq : (qs.card : ℝ) * 177 =
        ∑ p ∈ z.G, if p.card = 5 then (177 : ℝ) else 0 := by
      rw [← sum_filter]
      change (qs.card : ℝ) * 177 = ∑ _p ∈ qs, (177 : ℝ)
      simp
    rw [z.excessHigh,H,hq,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    split_ifs with h
    · norm_num [h]
      linarith [z.weightFive p hp h]
    have hc : (6 : ℝ) ≤ p.card := by
      exact_mod_cast (show 6 ≤ p.card by have := (z.mem_G.mp hp).2; omega)
    linarith only [mul_nonneg (sub_nonneg.mpr hc) (z.hw p (z.highSubset hp)).le]
  have hq : 1 < qs.card := by
    by_contra! h
    have hr : (qs.card : ℝ) ≤ 1 := by exact_mod_cast h
    linarith [z.excess_le]
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hq
  obtain ⟨ha,hqa⟩ := mem_filter.mp ha
  obtain ⟨hb,hqb⟩ := mem_filter.mp hb
  rcases le_total (z.w b) (z.w a) with h | h
  · exact ⟨a,b,ha,hb,hab,hqa,hqb,h⟩
  exact ⟨b,a,hb,ha,hab.symm,hqb,hqa,h⟩

/-- Two quints leave five or more sites without any high edge.
The eleven four-edges cannot supply the deficit needed on all of them. -/
private theorem two27_third (hf : z.F.card = 11) {a b : Edge} (ha : a ∈ z.G) (hb : b ∈ z.G)
    (hab : a ≠ b) (hqa : a.card = 5) (hqb : b.card = 5) :
    ∃ c ∈ z.G, a ≠ c ∧ b ≠ c ∧ z.G = {a,b,c} := by
  let R := (z.G.erase a).erase b
  have hba := mem_erase.mpr ⟨hab.symm,hb⟩
  have hr : R.card = z.G.card - 1 - 1 := by
    simp only [R,card_erase_of_mem hba,card_erase_of_mem ha]
  have hne : R.Nonempty := by
    by_contra h
    let o : Edge := univ \ (a ∪ b)
    have ho : 5 ≤ o.card := by
      have hi := card_pos.mpr (z.hi a (z.highSubset ha) b (z.highSubset hb))
      have hsize := card_union_add_card_inter a b
      simp only [o,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    have hd := z.outsideDeficit o ⟨a,ha⟩ (by
      intro i hi p hp hip
      have hou := (mem_sdiff.mp hi).2
      have hpa : p ≠ a := fun eq => hou (mem_union_left _ (eq ▸ hip))
      have hpb : p ≠ b := fun eq => hou (mem_union_right _ (eq ▸ hip))
      exact h ⟨p,mem_erase.mpr ⟨hpb,mem_erase.mpr ⟨hpa,hp⟩⟩⟩)
    have hor : (5 : ℝ) ≤ o.card := by exact_mod_cast ho
    norm_num [D,hf] at hd
    have hm : z.H = z.w a + z.w b := by
      have he := not_nonempty_iff_eq_empty.mp h
      change (z.G.erase a).erase b = ∅ at he
      have hb0 := sum_erase_add (z.G.erase a) z.w hba
      rw [he,sum_empty] at hb0
      unfold H
      linarith only [hb0,sum_erase_add z.G z.w ha]
    linarith only [hd,hor,z.hW,hm,z.weightFive a ha hqa,z.weightFive b hb hqb]
  have := card_pos.mpr hne
  have := z.card_parts
  have := z.hs
  obtain ⟨c,hc⟩ := card_eq_one.mp (show R.card = 1 by omega)
  have hcr : c ∈ R := by simp [hc]
  have hcg := mem_of_mem_erase (mem_of_mem_erase hcr)
  refine ⟨c,hcg,(mem_erase.mp (mem_of_mem_erase hcr)).1.symm,(mem_erase.mp hcr).1.symm,?_⟩
  rw [← insert_erase ha,← insert_erase hba]
  change insert a (insert b R) = _
  rw [hc]

private theorem two27_single (a b : Edge) (ha : a ∈ z.G) (hb : b ∈ z.G)
    (hab : a ≠ b) (hqa : a.card = 5) (hs : 705 < 4*z.w a + z.w b) :
    (a ∩ b).card = 1 := by
  have haS := z.highSubset ha
  have hbS := z.highSubset hb
  let charge (p : Edge) := (((a ∩ p).card : ℝ) - 1) * z.w p
  have nonneg (p : Edge) (hp : p ∈ z.s.erase a) : 0 ≤ charge p := by
    have hpS := mem_of_mem_erase hp
    have hit : (1 : ℝ) ≤ (a ∩ p).card := by
      exact_mod_cast card_pos.mpr (z.hi a haS p hpS)
    exact mul_nonneg (sub_nonneg.mpr hit) (z.hw p hpS).le
  have budget := edgeLoadOverlap z.s z.w z.W z.hm a haS
  change _ = _ + _ + ∑ p ∈ z.s.erase a, charge p at budget
  have capped := sumLoadsCap z.s z.w 405 z.hc a
  norm_num [hqa] at budget capped
  have one := card_pos.mpr (z.hi a haS b hbS)
  by_contra h
  have two : (2 : ℝ) ≤ (a ∩ b).card := by
    exact_mod_cast (show 2 ≤ (a ∩ b).card by omega)
  have bound := single_le_sum nonneg (mem_erase.mpr ⟨hab.symm,hbS⟩)
  dsimp [charge] at bound
  linarith only [bound,hs,budget,capped,z.hW,mul_nonneg (sub_nonneg.mpr two) (z.hw b hbS).le]

private theorem two27_degree {i : Fin 14} {y : ℝ} {n : ℕ}
    (hl : 405 ≤ 100 * (z.degree i : ℝ) + y)
    (hs : 100 * (n : ℝ) + y < 405) : n + 1 ≤ z.degree i := by
  by_contra! h
  have hd : (z.degree i : ℝ) ≤ n := by exact_mod_cast (show z.degree i ≤ n by omega)
  linarith

/-- Each site in p improves the estimate 5 − 2·1_a − 2·1_b − 1_c by one.
A sext needs one such site, a seven-edge needs two. -/
private theorem two27_signed (hf : z.F.card = 11) {a b c : Edge}
    (hqa : a.card = 5) (hqb : b.card = 5) (p : Edge) (hsize : c.card < 6 + p.card)
    (hp : ∀ i ∈ p, (i ∈ b ∧ i ∈ c) ∨
      (i ∈ a ∧ i ∈ b ∧ z.w a + z.w b < 305) ∨
      (i ∈ a ∧ i ∈ c ∧ z.w a + z.w c < 205))
    (ha : z.w a ≤ 705/4) (ht : z.w c ≤ 75) (ht0 : 0 ≤ z.w c) (hbt : z.w b + z.w c ≤ 195)
    (hstar : ∀ i, i ∉ a → i ∉ b → i ∉ c → 5 ≤ z.degree i)
    (hload : ∀ i, 405 ≤ 100 * (z.degree i : ℝ) + ((if i ∈ a then z.w a else 0) +
      (if i ∈ b then z.w b else 0) + (if i ∈ c then z.w c else 0))) : False := by
  have hpoint (i : Fin 14) :
      5 + (if i ∈ p then 1 else 0) ≤ z.degree i + (if i ∈ a then 2 else 0) +
        (if i ∈ b then 2 else 0) + (if i ∈ c then 1 else 0) := by
    have h := hload i
    by_cases hib : i ∈ b
    · by_cases hia : i ∈ a
      · have hd := z.fourAtVertex i
        by_cases hic : i ∈ c
        · simp [hia,hib,hic]; split <;> omega
        by_cases hip : i ∈ p
        · have hlt := hp i hip
          simp [hic] at hlt
          have hd2 : 2 ≤ z.degree i := by
            apply z.two27_degree (n := 1) h
            norm_num [hia,hib,hic]
            linarith only [hlt.2.2]
          simp [hia,hib,hic,hip]; omega
        simp [hia,hib,hic,hip]; omega
      have hd : 3 ≤ z.degree i := by
        apply z.two27_degree (n := 2) h
        by_cases hic : i ∈ c <;> norm_num [hia,hib,hic] <;> linarith
      by_cases hic : i ∈ c
      · simp [hia,hib,hic]; split <;> omega
      have hip : i ∉ p := fun hi => by have := hp i hi; simp [hia,hic] at this
      simp [hia,hib,hic,hip]; omega
    by_cases hia : i ∈ a
    · by_cases hic : i ∈ c
      · by_cases hip : i ∈ p
        · have hlt := hp i hip
          simp [hib] at hlt
          have hd : 3 ≤ z.degree i := by
            apply z.two27_degree (n := 2) h
            norm_num [hia,hib,hic]
            linarith only [hlt.2.2]
          simp [hia,hib,hic,hip]; omega
        have hd : 2 ≤ z.degree i := by
          apply z.two27_degree (n := 1) h
          norm_num [hia,hib,hic]
          linarith
        simp [hia,hib,hic,hip]; omega
      have hd : 3 ≤ z.degree i := by
        apply z.two27_degree (n := 2) h
        norm_num [hia,hib,hic]
        linarith
      have hip : i ∉ p := fun hi => by have := hp i hi; simp [hib,hic] at this
      simp [hia,hib,hic,hip]; omega
    have hip : i ∉ p := fun hi => by have := hp i hi; simp [hia,hib] at this
    by_cases hic : i ∈ c
    · have hd : 4 ≤ z.degree i := by
        apply z.two27_degree (n := 3) h
        norm_num [hia,hib,hic]
        linarith
      simp [hia,hib,hic,hip]; omega
    simpa [hia,hib,hic,hip] using hstar i hia hib hic
  have hsum := sum_le_sum (s := (univ : Edge)) (fun i _ => hpoint i)
  simp only [sum_add_distrib,z.two27_count hf,← sum_filter,sum_const,nsmul_eq_mul,
    Nat.cast_id,mul_one,card_univ,Fintype.card_fin,filter_mem_eq_inter,univ_inter,hqa,hqb] at hsum
  omega

/-- When the third edge weighs less than 115/4, all
eight sites exclusive to one quint require at least three fours. -/
private theorem two27_light (hf : z.F.card = 11) {a b c : Edge}
    (hqa : a.card = 5) (hqb : b.card = 5) (hab : (a ∩ b).card = 1)
    (ha : z.w a ≤ 705/4) (hb : z.w b ≤ 705/4) (ht : z.w c < 115/4)
    (hload : ∀ i, 405 ≤ 100 * (z.degree i : ℝ) + ((if i ∈ a then z.w a else 0) +
      (if i ∈ b then z.w b else 0) + (if i ∈ c then z.w c else 0))) : False := by
  have hpoint (i : Fin 14) : 4 ≤ z.degree i + (if i ∈ a then 1 else 0) +
      (if i ∈ b then 1 else 0) + (if i ∈ a ∩ b then 1 else 0) := by
    have h := hload i
    by_cases hia : i ∈ a
    · by_cases hib : i ∈ b
      · have := z.fourAtVertex i
        simp [hia,hib]; omega
      have hd : 3 ≤ z.degree i := by
        apply z.two27_degree (n := 2) h
        by_cases hic : i ∈ c <;> norm_num [hia,hib,hic] <;> linarith
      simp [hia,hib]; omega
    by_cases hib : i ∈ b
    · have hd : 3 ≤ z.degree i := by
        apply z.two27_degree (n := 2) h
        by_cases hic : i ∈ c <;> norm_num [hia,hib,hic] <;> linarith
      simp [hia,hib]; omega
    simp [hia,hib]
    apply z.two27_degree (n := 3) h
    by_cases hic : i ∈ c <;> norm_num [hia,hib,hic]; linarith
  have hsum := sum_le_sum (s := (univ : Edge)) (fun i _ => hpoint i)
  simp [sum_add_distrib,z.two27_count hf,hqa,hqb,hab,-mem_inter] at hsum

/-- Every common quint site contributes. If only one is common, c must meet
the quint union at least twice. The only possible obstruction to the second
contribution would be a heavy intersection with a, which is itself unique. -/
private theorem two27_bonus {a b c : Edge} (ha : a ∈ z.G) (hb : b ∈ z.G) (hc : c ∈ z.G)
    (hac : a ≠ c) (hqa : a.card = 5) (hqb : b.card = 5) (hqc : c.card = 7)
    (ht : z.w c ≤ 75/2) (hpair : z.w a + z.w b < 305) :
    ∃ p : Edge, c.card < 6 + p.card ∧ ∀ i ∈ p, (i ∈ b ∧ i ∈ c) ∨
      (i ∈ a ∧ i ∈ b ∧ z.w a + z.w b < 305) ∨
      (i ∈ a ∧ i ∈ c ∧ z.w a + z.w c < 205) := by
  classical
  let omitSites := if z.w a + z.w c < 205 then a ∩ b else a ∩ c
  let extra := ((a ∪ b) ∩ c) \ omitSites
  have hj := card_pos.mpr (z.hi a (z.highSubset ha) b (z.highSubset hb))
  have homit : omitSites.card ≤ (a ∩ b).card := by
    dsimp only [omitSites]
    split
    · exact le_rfl
    rw [z.two27_single a c ha hc hac hqa (by linarith)]
    exact hj
  have disj : Disjoint (a ∩ b) extra := by
    apply disjoint_left.mpr
    intro i hi he
    have hia := (mem_inter.mp hi).1
    have hic := (mem_inter.mp (mem_sdiff.mp he).1).2
    apply (mem_sdiff.mp he).2
    dsimp only [omitSites]
    split
    · exact hi
    exact mem_inter.mpr ⟨hia,hic⟩
  refine ⟨(a ∩ b) ∪ extra,?_,?_⟩
  · have hcount := card_union_add_card_inter a b
    have hmin := card_union_add_card_inter (a ∪ b) c
    have hmax : ((a ∪ b) ∪ c).card ≤ 14 := by
      simpa using card_le_univ ((a ∪ b) ∪ c)
    have hsub : (a ∪ b) ∩ c ⊆ omitSites ∪ extra := by
      intro i hi
      by_cases h : i ∈ omitSites
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
    have hupper := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_union_of_disjoint disj]
    omega
  intro i hi
  rcases mem_union.mp hi with hj | he
  · exact Or.inr (Or.inl ⟨(mem_inter.mp hj).1,(mem_inter.mp hj).2,hpair⟩)
  obtain ⟨hu,hnot⟩ := mem_sdiff.mp he
  obtain ⟨hin,hic⟩ := mem_inter.mp hu
  rcases mem_union.mp hin with hia | hib
  · refine Or.inr (Or.inr ⟨hia,hic,?_⟩)
    by_contra bad
    apply hnot
    simpa only [omitSites,ite_eq_right bad] using (mem_inter.mpr ⟨hia,hic⟩ : i ∈ a ∩ c)
  exact Or.inl ⟨hib,hic⟩

/-- Eleven fours force exactly three higher edges, each of size five. -/
theorem all_three (z : Near) (hf : z.F.card = 11) :
    z.G.card = 3 ∧ ∀ q ∈ z.G, q.card = 5 := by
  have hd : z.D = 1100 - z.W + z.H := by norm_num [D,hf]
  have hH : 315 ≤ z.H := by linarith only [hd,z.deficit_min,z.hW]
  obtain ⟨a,b,ha,hb,hab,hqa,hqb,hba⟩ := z.two27_exist hH
  obtain ⟨c,hc,hac,hbc,hG⟩ := z.two27_third hf ha hb hab hqa hqb
  have hg : z.G.card = 3 := by simp [hG,hab,hac,hbc]
  refine ⟨hg,?_⟩
  suffices hqc : c.card = 5 by
    intro q hq
    simp only [hG,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  by_contra hneq
  have hc6 : 6 ≤ c.card := by have := (z.mem_G.mp hc).2; omega
  have tight := z.tight (by have := z.card_parts; omega)
  have hload (i : Fin 14) : 405 ≤ 100 * (z.degree i : ℝ) + ((if i ∈ a then z.w a else 0) +
      (if i ∈ b then z.w b else 0) + (if i ∈ c then z.w c else 0)) := by
    have hs := z.sum_parts (fun p => if i ∈ p then z.w p else 0)
    change load z.F z.w i + load z.G z.w i = load z.s z.w i at hs
    have he : load z.G z.w i = (if i ∈ a then z.w a else 0) +
        (if i ∈ b then z.w b else 0) + (if i ∈ c then z.w c else 0) := by
      simp [load,hG,hab,hac,hbc,add_assoc]
    have hpos : 0 ≤ load z.F z.deficit i := by
      rw [load,← sum_filter]
      exact sum_nonneg fun p hp => z.deficitNonneg p (mem_filter.mp hp).1
    linarith only [hs,he,tight i,hpos,z.deficitAt i]
  have hmass : z.H = z.w a + z.w b + z.w c := by simp [H,hG,hab,hac,hbc,add_assoc]
  have hex : z.E = z.H + ((c.card : ℝ) - 5)*z.w c := by
    rw [z.excessHigh,hmass,hG]
    norm_num [hab,hac,hbc,hqa,hqb]
    ring
  have ht := (z.hw c (z.highSubset hc)).le
  have hstar (i : Fin 14) (hia : i ∉ a) (hib : i ∉ b) (hic : i ∉ c) : 5 ≤ z.degree i := by
    apply z.star i
    intro p hp
    simp only [hG,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have h6 : (6 : ℝ) ≤ c.card := by exact_mod_cast hc6
  have hcost : z.H + z.w c ≤ z.E := by
    linarith only [hex,mul_nonneg (sub_nonneg.mpr h6) ht]
  have hct : z.w c ≤ 75 := by linarith only [hcost,hH,z.excess_le]
  have hbt : z.w b + z.w c ≤ 195 := by linarith only [hcost,hmass,hba,z.excess_le]
  rcases hc6.eq_or_lt with h | h
  · have hbc' := card_pos.mpr (z.hi b (z.highSubset hb) c (z.highSubset hc))
    exact z.two27_signed hf hqa hqb (b ∩ c) (by omega)
      (fun _ hi => Or.inl (mem_inter.mp hi)) (z.weightFive a ha hqa) hct ht hbt hstar hload
  have h7 : (7 : ℝ) ≤ c.card := by exact_mod_cast (show 7 ≤ c.card by omega)
  have hstrong : z.H + 2*z.w c ≤ z.E := by
    linarith only [hex,mul_nonneg (sub_nonneg.mpr h7) ht]
  by_cases hsmall : z.w c < 115/4
  · have hi := z.two27_single a b ha hb hab hqa (by linarith only [hH,hmass,hsmall,hba])
    exact z.two27_light hf hqa hqb hi (z.weightFive a ha hqa) (z.weightFive b hb hqb) hsmall hload
  have hqc : c.card = 7 := by
    by_contra bad
    have h8 : (8 : ℝ) ≤ c.card := by exact_mod_cast (show 8 ≤ c.card by omega)
    linarith only [hex,hH,z.excess_le,hsmall,mul_nonneg (sub_nonneg.mpr h8) ht]
  obtain ⟨p,hsize,hp⟩ := z.two27_bonus ha hb hc hac hqa hqb hqc
    (by linarith only [hstrong,hH,z.excess_le])
    (by linarith only [hstrong,z.excess_le,hsmall,hmass])
  exact z.two27_signed hf hqa hqb p hsize hp (z.weightFive a ha hqa) hct ht hbt hstar hload

end Mills018.Threshold.End27.Near
