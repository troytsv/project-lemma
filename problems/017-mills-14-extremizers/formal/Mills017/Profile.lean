module
public import Mills017.EliminateOutside

@[expose] public section
open Finset L14
namespace Mills017.EqualityData

variable (z : EqualityData)

def outside : Edge := (z.G.biUnion id)ᶜ
noncomputable def bad : Finset Edge := by classical exact z.F.filter (fun p => z.w p < 5)
noncomputable def good : Finset Edge := by classical exact z.F.filter (fun p => z.w p = 5)

theorem mem_outside {x} : x ∈ z.outside ↔ ∀ p ∈ z.G, x ∉ p := by simp [outside]
theorem mem_bad {p} : p ∈ z.bad ↔ p ∈ z.F ∧ z.w p < 5 := by classical simp [bad]
theorem mem_good {p} : p ∈ z.good ↔ p ∈ z.F ∧ z.w p = 5 := by classical simp [good]

theorem bad_good (f : Edge → ℕ) :
    (∑ p ∈ z.bad, f p) + (∑ p ∈ z.good, f p) = ∑ p ∈ z.F, f p := by
  classical
  have hh : z.good = z.F.filter (fun p => ¬ z.w p < 5) := by
    ext p
    rw [z.mem_good, mem_filter]
    constructor
    · rintro ⟨hp,h⟩; exact ⟨hp,by linarith⟩
    · rintro ⟨hp,h⟩; exact ⟨hp,by linarith [z.weightFour p hp]⟩
  rw [hh, bad, sum_filter_add_sum_filter_not]

theorem clean_inter {p q : Edge} (hp : p ∈ z.good) (hq : q ∈ z.s) (hne : q ≠ p) :
    (p ∩ q).card = 1 := by
  obtain ⟨hf,hw⟩ := z.mem_good.mp hp
  have pos (b) (hb : b ∈ z.s) : 1 ≤ (p ∩ b).card :=
    card_pos.mpr (z.hi p (z.fourSubset hf) b hb)
  have nn (b) (hb : b ∈ z.s.erase p) :
      0 ≤ (((p ∩ b).card : ℝ)-1) * z.w b := by
    have h := mem_of_mem_erase hb
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast pos b h)) (z.hw b h).le
  have hle := (single_le_sum nn (mem_erase.mpr ⟨hne,hq⟩)).trans (z.overlap p hf)
  rw [deficit, hw] at hle
  have hwq := z.hw q hq
  have one : ((p ∩ q).card : ℝ) ≤ 1 := by nlinarith
  exact le_antisymm (by exact_mod_cast one) (pos q hq)

theorem outside_degree_bad (hD : z.D = 4) {x} (hx : x ∈ z.outside) :
    z.degree x = 5 ∧ ∀ p ∈ z.bad, x ∈ p := by
  have low := z.star x (z.mem_outside.mp hx)
  have hle : load z.F z.deficit x ≤ 4 := by
    rw [← hD, ← z.sum_deficit]
    unfold load
    apply sum_le_sum
    intro p hp
    split_ifs <;> first | exact le_rfl | exact z.deficitNonneg p hp
  have hdeg : (z.degree x : ℝ) ≤ 5 := by linarith [z.deficitAt x,z.lowCap x]
  have heq := le_antisymm (by exact_mod_cast hdeg : z.degree x ≤ 5) low
  refine ⟨heq,?_⟩
  intro p hp
  obtain ⟨hf,hw⟩ := z.mem_bad.mp hp
  by_contra hxnot
  have strict : load z.F z.deficit x < ∑ b ∈ z.F, z.deficit b := by
    apply sum_lt_sum
    · intro b hb
      split_ifs <;> first | exact le_rfl | exact z.deficitNonneg b hb
    · refine ⟨p,hf,?_⟩
      simp [hxnot,deficit,hw]
  rw [z.sum_deficit,hD] at strict
  have h := z.deficitAt x
  rw [heq] at h
  norm_num at h
  linarith [z.lowCap x]

theorem bad_nonempty (hD : z.D = 4) : z.bad.Nonempty := by
  by_contra h
  have hz : (∑ p ∈ z.F, z.deficit p) = 0 := by
    apply sum_eq_zero
    intro p hp
    have hn : ¬ z.w p < 5 := fun hw => h ⟨p,z.mem_bad.mpr ⟨hp,hw⟩⟩
    dsimp [deficit]
    linarith [z.weightFour p hp]
  linarith [z.sum_deficit]

theorem clean_outside (hD : z.D = 4) (hG : z.G.card = 3) {p} (hp : p ∈ z.good) :
    (p ∩ z.outside).card = 1 := by
  classical
  obtain ⟨hf,hw⟩ := z.mem_good.mp hp
  obtain ⟨b,hb⟩ := z.bad_nonempty hD
  have sub : z.outside ⊆ b := fun x hx => (z.outside_degree_bad hD hx).2 b hb
  have hne : b ≠ p := fun heq => by have h := (z.mem_bad.mp hb).2; rw [heq,hw] at h; linarith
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
    rw [sum_congr rfl hg]; simp [hG]
  rw [sum3] at hh
  have hp4 := (z.mem_F.mp hf).2
  omega

theorem shape_counts (hD : z.D = 4) (hF : z.F.card = 11) (hG : z.G.card = 3)
    (hquint : ∀ p ∈ z.G, p.card = 5) :
    z.outside.card = 3 ∧ z.bad.card = 2 ∧ z.good.card = 9 := by
  classical
  have hsplit := z.bad_good (fun _ => 1)
  simp [hF] at hsplit
  have nonempty := z.bad_nonempty hD
  have hbound := z.outsideDeficit z.outside (card_pos.mp (by omega)) (fun x hx => z.mem_outside.mp hx)
  rw [hD] at hbound
  have o3 : z.outside.card ≤ 3 := by
    exact_mod_cast (show (z.outside.card : ℝ) ≤ 3 by linarith)
  have db : (∑ p ∈ z.bad, (p ∩ z.outside).card) = z.bad.card * z.outside.card := by
    apply Eq.trans (sum_congr rfl (fun p hp => congrArg card (inter_eq_right.mpr
      (fun x hx => (z.outside_degree_bad hD hx).2 p hp))))
    simp
  have dg : (∑ p ∈ z.good, (p ∩ z.outside).card) = z.good.card := by
    rw [sum_congr rfl (fun p hp => z.clean_outside hD hG hp)]; simp
  have hs := z.bad_good (fun p => (p ∩ z.outside).card)
  rw [db,dg] at hs
  have total : (∑ p ∈ z.F, (p ∩ z.outside).card) = z.outside.card * 5 := by
    calc
      _ = ∑ p ∈ z.F, ∑ x ∈ z.outside, (if x ∈ p then 1 else 0 : ℕ) := by
        apply sum_congr rfl; intro p hp
        rw [sum_boole]; congr 1; ext x; simp [and_comm]
      _ = ∑ x ∈ z.outside, z.degree x := by rw [sum_comm]; simp [degree]
      _ = _ := by rw [sum_congr rfl (fun x hx => (z.outside_degree_bad hD hx).1)]; simp
  rw [total] at hs
  have o1 : 1 ≤ z.outside.card := by
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hG
    have ha : a ∈ z.G := by simp [he]
    have hb : b ∈ z.G := by simp [he]
    have hc : c ∈ z.G := by simp [he]
    have iab := card_pos.mpr (z.hi a (z.highSubset ha) b (z.highSubset hb))
    have iac := card_pos.mpr (z.hi a (z.highSubset ha) c (z.highSubset hc))
    have sub : a ∩ c ⊆ (a ∪ b) ∩ c := inter_subset_inter (subset_union_left) (Subset.rfl)
    have he1 := card_union_add_card_inter a b
    have he2 := card_union_add_card_inter (a ∪ b) c
    have bound : ((a ∪ b) ∪ c).card ≤ 13 := by
      have := card_le_card sub
      have := hquint a ha
      have := hquint b hb
      have := hquint c hc
      omega
    simpa only [outside,he,biUnion_insert,singleton_biUnion,id_eq,← union_assoc,
      card_compl,Fintype.card_fin] using (show 1 ≤ 14 - ((a ∪ b) ∪ c).card by omega)
  interval_cases n : z.outside.card <;> omega

end Mills017.EqualityData
