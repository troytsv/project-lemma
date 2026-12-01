module

public import Mills018.Threshold.ProfileMass

@[expose] public section
open Finset L14
namespace Mills018.Threshold.Near

variable (z : Near)

def outside : Edge := (z.G.biUnion id)ᶜ

def clean (p : Edge) : Prop := ∀ q ∈ z.s, q ≠ p → (p ∩ q).card = 1

noncomputable def bad : Finset Edge := by classical exact z.F.filter (fun p => ¬ z.clean p)

noncomputable def good : Finset Edge := by classical exact z.F.filter z.clean

theorem mem_outside {x} : x ∈ z.outside ↔ ∀ p ∈ z.G, x ∉ p := by simp [outside]

theorem mem_bad {p} : p ∈ z.bad ↔ p ∈ z.F ∧ ¬ z.clean p := by classical simp [bad]

theorem mem_good {p} : p ∈ z.good ↔ p ∈ z.F ∧ z.clean p := by classical simp [good]

theorem disjointBadGood : Disjoint z.bad z.good := by
  exact disjoint_left.mpr fun _ hb hg => (z.mem_bad.mp hb).2 (z.mem_good.mp hg).2

theorem unionBadGood : z.bad ∪ z.good = z.F := by
  classical
  ext p
  simp [z.mem_bad,z.mem_good,← and_or_left]
  exact fun _ => em' (z.clean p)

theorem clean_inter {p q : Edge} (hp : p ∈ z.good) (hq : q ∈ z.s) (hne : q ≠ p) :
    (p ∩ q).card = 1 := (z.mem_good.mp hp).2 q hq hne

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
  have hdeg : z.degree x = 5 := by
    by_contra h
    have h6 : (6 : ℝ) ≤ z.degree x := by exact_mod_cast (show 6 ≤ z.degree x by omega)
    linarith [z.deficitAt x]
  have hspent : 1220 ≤ load z.F z.deficit x := by
    have heq := z.deficitAt x
    rw [hdeg] at heq
    norm_num at heq
    linarith
  refine ⟨hdeg,fun p hp => ?_⟩
  obtain ⟨hpF,hnot⟩ := z.mem_bad.mp hp
  by_contra hxp
  have hpD : z.deficit p ≤ z.H - 5364 := by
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
    linarith
  apply hnot
  intro q hq hne
  have hpos := card_pos.mpr (z.hi p (z.fourSubset hpF) q hq)
  by_contra hcard
  have h2 : 2 ≤ (p ∩ q).card := by omega
  have hql := z.overlap_single hpF hq hne h2
  rw [← z.unionFG, mem_union] at hq
  rcases hq with hqF | hqG
  · have hqD : z.deficit q + z.deficit p ≤ z.D := by
      rw [← z.sum_deficit, ← sum_erase_add z.F z.deficit hpF]
      exact add_le_add (single_le_sum (fun b hb => z.deficitNonneg b (mem_of_mem_erase hb))
        (mem_erase.mpr ⟨hne,hqF⟩)) le_rfl
    unfold deficit at hqD hpD hql
    linarith
  · linarith [(z.profile_high hF).2 q hqG |>.2]

private theorem clean_deficit {p : Edge} (hp : p ∈ z.good) : 3 * z.deficit p ≤ z.S := by
  obtain ⟨hpF,_⟩ := z.mem_good.mp hp
  have hcard := (z.mem_F.mp hpF).2
  have hz : (∑ q ∈ z.s.erase p, (((p ∩ q).card : ℝ) - 1) * z.w q) = 0 := by
    apply sum_eq_zero
    intro q hq
    rw [z.clean_inter hp (mem_of_mem_erase hq) (mem_erase.mp hq).1]
    simp
  have h := edgeLoadOverlap z.s z.w 20688 z.hm p (z.fourSubset hpF)
  rw [hz] at h
  norm_num [hcard] at h
  have hs : (∑ i ∈ p, z.slack i) ≤ z.S := by
    rw [← z.sum_slack]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => z.slackNonneg i)
  simp only [slack,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard,Nat.cast_ofNat] at hs
  unfold deficit
  linarith

private theorem bad_nonempty (hF : z.F.card = 11) : z.bad.Nonempty := by
  obtain ⟨_,_,hS,_⟩ := z.profile_mass_bounds hF
  by_contra h
  have bound : z.D ≤ 308 := by
    rw [← z.sum_deficit]
    calc
      _ ≤ ∑ _p ∈ z.F, (28 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hg : p ∈ z.good := by
          by_contra hng
          exact h ⟨p,z.mem_bad.mpr ⟨hp,fun hc => hng (z.mem_good.mpr ⟨hp,hc⟩)⟩⟩
        linarith [z.clean_deficit hg]
      _ = _ := by norm_num [hF]
  linarith [z.deficit_min]

theorem clean_outside (hF : z.F.card = 11) {p} (hp : p ∈ z.good) :
    (p ∩ z.outside).card = 1 := by
  classical
  obtain ⟨hf,hclean⟩ := z.mem_good.mp hp
  obtain ⟨b,hb⟩ := z.bad_nonempty hF
  have sub : z.outside ⊆ b := fun x hx => (z.outside_degree_bad hF hx).2 b hb
  have hne : b ≠ p := fun heq => (z.mem_bad.mp hb).2 (heq ▸ hclean)
  have ub := card_le_card (inter_subset_inter (Subset.rfl : p ⊆ p) sub)
  rw [z.clean_inter hp (z.fourSubset (z.mem_bad.mp hb).1) hne] at ub
  have hg (q) (hq : q ∈ z.G) : (p ∩ q).card = 1 :=
    z.clean_inter hp (z.highSubset hq) (fun e => (disjoint_left.mp z.disjointFG hf) (e ▸ hq))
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

theorem shape_counts (hF : z.F.card = 11) :
    z.outside.card = 3 ∧ z.bad.card = 2 ∧ z.good.card = 9 := by
  classical
  obtain ⟨hG,hquint⟩ := z.profile_high hF
  obtain ⟨_,hH,_,hD⟩ := z.profile_mass_bounds hF
  have hsplit := card_union_of_disjoint z.disjointBadGood
  rw [z.unionBadGood,hF] at hsplit
  have hbound := z.outsideDeficit z.outside (card_pos.mp (by omega))
    (fun x hx => z.mem_outside.mp hx)
  have o3 : z.outside.card ≤ 3 := by
    by_contra! h
    have h4 : (4 : ℝ) ≤ z.outside.card := by exact_mod_cast h
    linarith
  have db : (∑ p ∈ z.bad, (p ∩ z.outside).card) = z.bad.card * z.outside.card := by
    apply Eq.trans (sum_congr rfl (fun p hp => congrArg card (inter_eq_right.mpr
      (fun x hx => (z.outside_degree_bad hF hx).2 p hp))))
    simp
  have dg : (∑ p ∈ z.good, (p ∩ z.outside).card) = z.good.card := by
    rw [sum_congr rfl (fun p hp => z.clean_outside hF hp)]
    simp
  have hs := sum_union (f := fun p => (p ∩ z.outside).card) z.disjointBadGood
  rw [z.unionBadGood,db,dg] at hs
  have total : (∑ p ∈ z.F, (p ∩ z.outside).card) = z.outside.card * 5 := by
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
  rw [total] at hs
  have o1 : 1 ≤ z.outside.card := by
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hG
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
  interval_cases n : z.outside.card <;> omega

end Mills018.Threshold.Near
