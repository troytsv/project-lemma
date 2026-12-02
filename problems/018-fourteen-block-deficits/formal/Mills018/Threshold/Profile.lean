module

public import Mills018.Threshold.ProfileMass

@[expose] public section
open Finset L14
namespace Mills018.Threshold.Near

variable (z : Near)

def outside : Edge := (z.G.biUnion id)ᶜ

noncomputable def bad : Finset Edge := by classical exact z.F.filter (fun p => z.outside ⊆ p)
noncomputable def good : Finset Edge := by classical exact z.F.filter (fun p => ¬ z.outside ⊆ p)

theorem mem_outside {x} : x ∈ z.outside ↔ ∀ p ∈ z.G, x ∉ p := by simp [outside]

theorem mem_bad {p} : p ∈ z.bad ↔ p ∈ z.F ∧ z.outside ⊆ p := by classical simp [bad]
theorem mem_good {p} : p ∈ z.good ↔ p ∈ z.F ∧ ¬ z.outside ⊆ p := by classical simp [good]

theorem disjointBadGood : Disjoint z.bad z.good :=
  disjoint_left.mpr fun _ hb hg => (z.mem_good.mp hg).2 (z.mem_bad.mp hb).2

theorem unionBadGood : z.bad ∪ z.good = z.F := by
  classical
  ext p
  simp [z.mem_bad,z.mem_good,← and_or_left]
  exact fun _ => em _

private theorem overlap_single {p q : Edge} (hp : p ∈ z.F) (hq : q ∈ z.s)
    (hne : q ≠ p) (hcard : 2 ≤ (p ∩ q).card) : z.w q ≤ 3 * z.deficit p := by
  have chargeNonneg (b : Edge) (hb : b ∈ z.s.erase p) :
      0 ≤ (((p ∩ b).card : ℝ) - 1) * z.w b := by
    have hbs := mem_of_mem_erase hb
    have hpos : (1 : ℝ) ≤ (p ∩ b).card := by
      exact_mod_cast card_pos.mpr (z.hi p (z.fourSubset hp) b hbs)
    exact mul_nonneg (sub_nonneg.mpr hpos) (z.hw b hbs).le
  have hc : (2 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast hcard
  have hl := (single_le_sum chargeNonneg (mem_erase.mpr ⟨hne,hq⟩)).trans (z.overlap p hp)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (z.hw q hq).le]

private theorem overlap_pair {p q r : Edge} (hp : p ∈ z.F)
    (hq : q ∈ z.s) (hr : r ∈ z.s) (hqp : q ≠ p) (hrp : r ≠ p) (hqr : q ≠ r)
    (hq2 : 2 ≤ (p ∩ q).card) (hr2 : 2 ≤ (p ∩ r).card) :
    z.w q + z.w r ≤ 3 * z.deficit p := by
  let charge (b : Edge) := (((p ∩ b).card : ℝ) - 1) * z.w b
  have hnon (b : Edge) (hb : b ∈ z.s.erase p) : 0 ≤ charge b := by
    have hbs := mem_of_mem_erase hb
    have hpos : (1 : ℝ) ≤ (p ∩ b).card := by
      exact_mod_cast card_pos.mpr (z.hi p (z.fourSubset hp) b hbs)
    exact mul_nonneg (sub_nonneg.mpr hpos) (z.hw b hbs).le
  have hpay (b : Edge) (hb : b ∈ z.s) (h2 : 2 ≤ (p ∩ b).card) : z.w b ≤ charge b := by
    have hcast : (2 : ℝ) ≤ (p ∩ b).card := by exact_mod_cast h2
    dsimp [charge]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcast) (z.hw b hb).le]
  have hsub : ({q,r} : Finset Edge) ⊆ z.s.erase p := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_erase.mpr ⟨hqp,hq⟩
    · exact mem_erase.mpr ⟨hrp,hr⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun b hb _ => hnon b hb)
  have hov := z.overlap p hp
  simp [hqr] at hsum
  change (∑ b ∈ z.s.erase p, charge b) ≤ _ at hov
  linarith [hpay q hq hq2,hpay r hr hr2]

theorem outside_degree_bad (hF : z.F.card = 11) {x} (hx : x ∈ z.outside) :
    z.degree x = 5 ∧ ∀ p ∈ z.bad, x ∈ p := by
  obtain ⟨_,hH,_,hD⟩ := z.profile_mass_bounds hF
  have hstar := z.star x (z.mem_outside.mp hx)
  have hcap := z.lowCap x
  have hbudget : load z.F z.deficit x ≤ z.D := by
    rw [← z.sum_deficit]
    unfold load
    apply sum_le_sum
    intro p hp
    split_ifs
    · exact le_rfl
    · exact z.deficitNonneg p hp
  refine ⟨?_,fun p hp => (z.mem_bad.mp hp).2 hx⟩
  by_contra h
  have h6 : (6 : ℝ) ≤ z.degree x := by exact_mod_cast (show 6 ≤ z.degree x by omega)
  linarith [z.deficitAt x]

private theorem good_deficit (hF : z.F.card = 11) {p} (hp : p ∈ z.good) :
    z.deficit p ≤ z.H - 7812 := by
  classical
  obtain ⟨hpF, hmiss⟩ := z.mem_good.mp hp
  obtain ⟨x,hx,hxp⟩ := not_subset.mp hmiss
  obtain ⟨hdeg,_⟩ := z.outside_degree_bad hF hx
  have hl : 1876 ≤ load z.F z.deficit x := by
    have he := z.deficitAt x
    rw [hdeg] at he
    norm_num at he
    linarith [z.lowCap x]
  have h := calc
    load z.F z.deficit x + z.deficit p =
        (∑ q ∈ z.F.erase p, if x ∈ q then z.deficit q else 0) + z.deficit p := by
      unfold load
      rw [← sum_erase_add z.F (fun q => if x ∈ q then z.deficit q else 0) hpF]
      simp [hxp]
    _ ≤ (∑ q ∈ z.F.erase p, z.deficit q) + z.deficit p := by
      gcongr with q hq
      split_ifs
      · exact le_rfl
      · exact z.deficitNonneg q (mem_of_mem_erase hq)
    _ = z.D := by rw [sum_erase_add z.F z.deficit hpF,z.sum_deficit]
  linarith [(z.profile_mass_bounds hF).2.2.2]

private theorem good_high (hF : z.F.card = 11) {p q}
    (hp : p ∈ z.good) (hq : q ∈ z.G) : (p ∩ q).card = 1 := by
  have hpF := (z.mem_good.mp hp).1
  have hpos := card_pos.mpr (z.hi p (z.fourSubset hpF) q (z.highSubset hq))
  by_contra h
  have h2 : 2 ≤ (p ∩ q).card := by omega
  have hne : q ≠ p := fun eq => disjoint_left.mp z.disjointFG hpF (eq ▸ hq)
  linarith [z.overlap_single hpF (z.highSubset hq) hne h2,z.good_deficit hF hp,
    (z.profile_high hF).2 q hq |>.2]

private theorem good_good (hF : z.F.card = 11) {p q}
    (hp : p ∈ z.good) (hq : q ∈ z.good) (hne : q ≠ p) : (p ∩ q).card = 1 := by
  have hpF := (z.mem_good.mp hp).1
  have hqF := (z.mem_good.mp hq).1
  have hpos := card_pos.mpr (z.hi p (z.fourSubset hpF) q (z.fourSubset hqF))
  by_contra h
  have h2 : 2 ≤ (p ∩ q).card := by omega
  have hbound := z.overlap_single hpF (z.fourSubset hqF) hne h2
  have hpD := z.good_deficit hF hp
  have hqD := z.good_deficit hF hq
  unfold deficit at hbound hpD hqD
  linarith [(z.profile_mass_bounds hF).2.1]

private theorem outside_bounds (hF : z.F.card = 11) :
    1 ≤ z.outside.card ∧ z.outside.card ≤ 3 := by
  classical
  obtain ⟨hG,hquint⟩ := z.profile_high hF
  obtain ⟨_,hH,_,hD⟩ := z.profile_mass_bounds hF
  have hbound := z.outsideDeficit z.outside (card_pos.mp (by omega)) (fun x hx => z.mem_outside.mp hx)
  refine ⟨?_,?_⟩
  · obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hG
    have ha : a ∈ z.G := by simp [he]
    have hb : b ∈ z.G := by simp [he]
    have hc : c ∈ z.G := by simp [he]
    have iab := card_pos.mpr (z.hi a (z.highSubset ha) b (z.highSubset hb))
    have iac := card_pos.mpr (z.hi a (z.highSubset ha) c (z.highSubset hc))
    have sub : a ∩ c ⊆ (a ∪ b) ∩ c := inter_subset_inter subset_union_left Subset.rfl
    have he1 := card_union_add_card_inter a b
    have he2 := card_union_add_card_inter (a ∪ b) c
    have bound : ((a ∪ b) ∪ c).card ≤ 13 := by
      have := card_le_card sub
      have := (hquint a ha).1
      have := (hquint b hb).1
      have := (hquint c hc).1
      omega
    simpa only [outside,he,biUnion_insert,singleton_biUnion,id_eq,← union_assoc,
      card_compl,Fintype.card_fin] using (show 1 ≤ 14 - ((a ∪ b) ∪ c).card by omega)
  · by_contra! h
    have h4 : (4 : ℝ) ≤ z.outside.card := by exact_mod_cast (show 4 ≤ z.outside.card by omega)
    linarith

private theorem good_outside_bounds (hF : z.F.card = 11) {p} (hp : p ∈ z.good) :
    1 ≤ (p ∩ z.outside).card ∧ (p ∩ z.outside).card < z.outside.card := by
  classical
  obtain ⟨hf,hmiss⟩ := z.mem_good.mp hp
  obtain ⟨x,hxo,hxp⟩ := not_subset.mp hmiss
  have hsub : p ∩ z.outside ⊆ z.outside.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun h => hxp (h ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩
  have hstrict := card_le_card hsub
  rw [card_erase_of_mem hxo] at hstrict
  have hOpos := card_pos.mpr ⟨x,hxo⟩
  refine ⟨?_,by omega⟩
  have hg (q) (hq : q ∈ z.G) : (p ∩ q).card = 1 := z.good_high hF hp hq
  have cover : p ⊆ (p ∩ z.outside) ∪ (z.G.biUnion (fun q => p ∩ q)) := by
    intro x hx
    by_cases hxo : x ∈ z.outside
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hxo⟩)
    · rw [z.mem_outside] at hxo
      push Not at hxo
      obtain ⟨q,hq,hxq⟩ := hxo
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hx,hxq⟩⟩)
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hh := card_biUnion_le (s := z.G) (t := fun q => p ∩ q)
  have sum3 : (∑ q ∈ z.G, (p ∩ q).card) = 3 := by
    rw [sum_congr rfl hg]
    simp [(z.profile_high hF).1]
  rw [sum3] at hh
  have hp4 := (z.mem_F.mp hf).2
  omega

private theorem good_no_common (hF : z.F.card = 11) {p} (hp : p ∈ z.good)
    {x} (hxo : x ∉ z.outside) (hx : ∀ q ∈ z.G, x ∈ q) : x ∉ p := by
  classical
  intro hxp
  have h₂ : 2 ≤ (p \ z.outside).card := by
    have := (z.good_outside_bounds hF hp).2
    have := (z.outside_bounds hF).2
    have h4 := (z.mem_F.mp (z.mem_good.mp hp).1).2
    have hsum := card_sdiff_add_card_inter p z.outside
    omega
  have hxp' := mem_sdiff.mpr ⟨hxp,hxo⟩
  have hpos : 0 < ((p \ z.outside).erase x).card := by rw [card_erase_of_mem hxp']; omega
  obtain ⟨y,hy⟩ := card_pos.mp hpos
  obtain ⟨hyx,hyr⟩ := mem_erase.mp hy
  obtain ⟨hyp,hyo⟩ := mem_sdiff.mp hyr
  rw [z.mem_outside] at hyo
  push Not at hyo
  obtain ⟨q,hq,hyq⟩ := hyo
  have sub : ({y,x} : Edge) ⊆ p ∩ q := by simp [insert_subset_iff,hyp,hxp,hyq,hx q hq]
  have hcard := card_le_card sub
  simp [hyx,z.good_high hF hp hq] at hcard

private theorem bad_tip {q} (hq : q ∈ z.bad) (ho : z.outside.card = 3) :
    ∃ x ∉ z.outside, q = insert x z.outside ∧ ∀ p ∈ z.G, x ∈ p := by
  classical
  obtain ⟨hf,hsub⟩ := z.mem_bad.mp hq
  have h4 := (z.mem_F.mp hf).2
  have hc := card_sdiff_add_card_inter q z.outside
  rw [inter_eq_right.mpr hsub,ho,h4] at hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (q \ z.outside).card by omega)
  obtain ⟨hxq,hxo⟩ := mem_sdiff.mp hx
  have he : q = insert x z.outside := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hxq hsub)
    rw [card_insert_of_notMem hxo,ho,h4]
  refine ⟨x,hxo,he,fun p hp => ?_⟩
  obtain ⟨y,hy⟩ := z.hi q (z.fourSubset hf) p (z.highSubset hp)
  obtain ⟨hyq,hyp⟩ := mem_inter.mp hy
  rw [he,mem_insert] at hyq
  rcases hyq with rfl | hyq
  · exact hyp
  · exact False.elim (z.mem_outside.mp hyq p hp hyp)

private theorem bad_nonempty (hF : z.F.card = 11) : z.bad.Nonempty := by
  classical
  obtain ⟨_,_,hS,_⟩ := z.profile_mass_bounds hF
  by_contra h
  have allGood (p) (hp : p ∈ z.F) : p ∈ z.good := by
    apply z.mem_good.mpr
    exact ⟨hp,fun hc => h ⟨p,z.mem_bad.mpr ⟨hp,hc⟩⟩⟩
  have upper (p) (hp : p ∈ z.F) : z.deficit p ≤ 140 := by
    have hg := allGood p hp
    have hz : (∑ q ∈ z.s.erase p, (((p ∩ q).card : ℝ) - 1) * z.w q) = 0 := by
      apply sum_eq_zero
      intro q hq
      have hqs := mem_of_mem_erase hq
      have hne := (mem_erase.mp hq).1
      rw [← z.unionFG,mem_union] at hqs
      rcases hqs with hqF | hqG
      · rw [z.good_good hF hg (allGood q hqF) hne]; norm_num
      · rw [z.good_high hF hg hqG]; norm_num
    have h := edgeLoadOverlap z.s z.w 30576 z.hm p (z.fourSubset hp)
    rw [hz] at h
    norm_num [(z.mem_F.mp hp).2] at h
    have hs : (∑ i ∈ p, z.slack i) ≤ z.S := by
      rw [← z.sum_slack]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => z.slackNonneg i)
    simp only [slack,sum_sub_distrib,sum_const,nsmul_eq_mul,(z.mem_F.mp hp).2,Nat.cast_ofNat] at hs
    unfold deficit
    linarith
  have hupper := sum_le_sum (s := z.F) upper
  simp [z.sum_deficit,hF] at hupper
  linarith [z.deficit_min]

private theorem outside_incidence (hF : z.F.card = 11) :
    (∑ p ∈ z.F, (p ∩ z.outside).card) = z.outside.card * 5 := by
  classical
  calc
    _ = ∑ p ∈ z.F, ∑ x ∈ z.outside, (if x ∈ p then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro p hp
      rw [sum_boole]
      congr 1
      ext x
      simp [and_comm]
    _ = ∑ x ∈ z.outside, z.degree x := by rw [sum_comm]; simp [degree]
    _ = _ := by rw [sum_congr rfl (fun x hx => (z.outside_degree_bad hF hx).1)]; simp

private theorem shape (hF : z.F.card = 11) :
    z.outside.card = 3 ∧ z.bad.card = 2 ∧ z.good.card = 9 ∧
      ∀ p ∈ z.good, (p ∩ z.outside).card = 1 := by
  classical
  obtain ⟨ho_lo,ho_hi⟩ := z.outside_bounds hF
  have hsplit := card_union_of_disjoint z.disjointBadGood
  rw [z.unionBadGood,hF] at hsplit
  have hbad (p) (hp : p ∈ z.bad) : (p ∩ z.outside).card = z.outside.card := by
    rw [inter_eq_right.mpr (z.mem_bad.mp hp).2]
  have hgood (p) (hp : p ∈ z.good) : 1 ≤ (p ∩ z.outside).card :=
    (z.good_outside_bounds hF hp).1
  have hsum := z.outside_incidence hF
  rw [← z.unionBadGood,sum_union z.disjointBadGood,sum_congr rfl hbad] at hsum
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hsum
  have hlow : z.good.card ≤ ∑ p ∈ z.good, (p ∩ z.outside).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using sum_le_sum hgood
  have ho : z.outside.card = 3 := by
    interval_cases n : z.outside.card <;> omega
  have hbpos := card_pos.mpr (z.bad_nonempty hF)
  have hble : z.bad.card ≤ 2 := by rw [ho] at hsum; omega
  have hb : z.bad.card = 2 := by
    by_contra hb
    have hb1 : z.bad.card = 1 := by omega
    let two := z.good.filter (fun p => 2 ≤ (p ∩ z.outside).card)
    have many : 1 < two.card := by
      have hupper : (∑ p ∈ z.good, (p ∩ z.outside).card) ≤ z.good.card + two.card := by
        calc
          _ ≤ ∑ p ∈ z.good, (1 + if 2 ≤ (p ∩ z.outside).card then 1 else 0) := by
            apply sum_le_sum
            intro p hp
            have h := (z.good_outside_bounds hF hp).2
            rw [ho] at h
            split_ifs <;> omega
          _ = _ := by simp [sum_add_distrib, two]
      rw [ho,hb1] at hsum
      omega
    obtain ⟨p,r,hpt,hrt,hpr⟩ := one_lt_card_iff.mp many
    obtain ⟨hp,hpO⟩ := mem_filter.mp hpt
    obtain ⟨hr,hrO⟩ := mem_filter.mp hrt
    obtain ⟨q,hq⟩ := card_eq_one.mp hb1
    have hqb : q ∈ z.bad := by simp [hq]
    obtain ⟨x,hxo,hqx,hxHigh⟩ := z.bad_tip hqb ho
    have hxq : x ∈ q := by rw [hqx]; exact mem_insert_self _ _
    have hxNo (r : Edge) (hr : r ∈ z.good) : x ∉ r := z.good_no_common hF hr hxo hxHigh
    have hload : load z.s z.w x = z.w q + z.H := by
      have hp := z.sum_parts (fun r => if x ∈ r then z.w r else 0)
      change load z.F z.w x + load z.G z.w x = load z.s z.w x at hp
      have hf : load z.F z.w x = z.w q := by
        unfold load
        rw [← z.unionBadGood,sum_union z.disjointBadGood,
          sum_congr rfl (fun r hr => ite_eq_right (hxNo r hr)),hq]
        simp [hxq]
      have hg : load z.G z.w x = z.H := by
        unfold load H
        exact sum_congr rfl (fun r hr => ite_eq_left (hxHigh r hr))
      linarith
    have hsl := single_le_sum (f := z.slack) (fun i _ => z.slackNonneg i) (mem_univ x)
    rw [z.sum_slack] at hsl
    unfold slack at hsl
    rw [hload] at hsl
    have hS : z.S ≤ 8232 - z.H := by
      unfold S
      rw [z.W_eq]
      linarith [z.high_le_excess]
    have subset (b : Edge) : z.outside ∩ b ⊆ q ∩ b :=
      inter_subset_inter (z.mem_bad.mp hqb).2 Subset.rfl
    have htwo (b : Edge) (h : 2 ≤ (b ∩ z.outside).card) : 2 ≤ (q ∩ b).card := by
      rw [inter_comm] at h
      exact h.trans (card_le_card (subset b))
    have hneq (b : Edge) (h : b ∈ z.good) : b ≠ q :=
      fun he => disjoint_left.mp z.disjointBadGood hqb (he ▸ h)
    have hpay := z.overlap_pair (z.mem_bad.mp hqb).1 (z.fourSubset (z.mem_good.mp hp).1)
      (z.fourSubset (z.mem_good.mp hr).1) (hneq p hp) (hneq r hr) hpr (htwo p hpO) (htwo r hrO)
    have hpD := z.good_deficit hF hp
    have hrD := z.good_deficit hF hr
    unfold deficit at hpD hrD hpay
    linarith [(z.profile_mass_bounds hF).2.1]
  have hg : z.good.card = 9 := by omega
  refine ⟨ho,hb,hg,fun p hp => ?_⟩
  rw [ho,hb] at hsum
  have exactSum : (∑ q ∈ z.good, (q ∩ z.outside).card) = z.good.card := by omega
  have eraseLower : (z.good.erase p).card ≤ ∑ q ∈ z.good.erase p, (q ∩ z.outside).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
      sum_le_sum (s := z.good.erase p) (fun q hq => hgood q (mem_of_mem_erase hq))
  rw [card_erase_of_mem hp] at eraseLower
  have hcombine := sum_erase_add z.good (fun q => (q ∩ z.outside).card) hp
  have := hgood p hp
  omega

theorem shape_counts (hF : z.F.card = 11) :
    z.outside.card = 3 ∧ z.bad.card = 2 ∧ z.good.card = 9 :=
  ⟨(z.shape hF).1,(z.shape hF).2.1,(z.shape hF).2.2.1⟩

theorem clean_outside (hF : z.F.card = 11) {p} (hp : p ∈ z.good) :
    (p ∩ z.outside).card = 1 := (z.shape hF).2.2.2 p hp

theorem clean_inter (hF : z.F.card = 11) {p q : Edge}
    (hp : p ∈ z.good) (hq : q ∈ z.s) (hne : q ≠ p) :
    (p ∩ q).card = 1 := by
  classical
  rw [← z.unionFG,mem_union] at hq
  rcases hq with hqF | hqG
  · by_cases hb : q ∈ z.bad
    · obtain ⟨x,hxo,hqx,hxHigh⟩ := z.bad_tip hb (z.shape hF).1
      have hxp := z.good_no_common hF hp hxo hxHigh
      have hcard : p ∩ q = p ∩ z.outside := by
        ext y
        rw [hqx]
        simp only [mem_inter,mem_insert]
        exact ⟨fun ⟨hyp,hy⟩ => ⟨hyp,hy.resolve_left (fun h => hxp (h ▸ hyp))⟩,
          fun ⟨hyp,hyo⟩ => ⟨hyp,Or.inr hyo⟩⟩
      rw [hcard,z.clean_outside hF hp]
    · exact z.good_good hF hp (z.mem_good.mpr ⟨hqF,fun h => hb (z.mem_bad.mpr ⟨hqF,h⟩)⟩) hne
  · exact z.good_high hF hp hqG

end Mills018.Threshold.Near
